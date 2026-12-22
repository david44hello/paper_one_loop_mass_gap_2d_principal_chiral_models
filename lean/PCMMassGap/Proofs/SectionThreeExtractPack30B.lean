-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeExtractFrame30B
public import PCMMassGap.Proofs.SectionThreeExtractSplit30B
import Mathlib

/-!
# Section 3, extraction: compensated packets

For a finite family `E` of matrices that acts as an orthonormal basis on the Lie algebra, the packet
`(1/8) ∑_g ∑_b ⟨E_b, y_0(g y)⟩ ⟨E_b, y_0(g z)⟩ - (y · z) S_0` has eight normalized derivatives of size
`C t² (1 + |y|)^64 (1 + |z|)^64`, and its second derivative along every affine field vanishes at the
identity. The same bounds are proved for products of three or more coordinates of the chart.
-/

@[expose] public section

namespace PCMMassGap

namespace Extract

open scoped BigOperators Matrix ContDiff
open Classical

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-! ### 1. Bounds -/

/-- Constant of a product of `n` factors. -/
noncomputable def prodConst (n : ℕ) : ℝ := 8 ^ 8 * ((n : ℝ) + 1) ^ 8

lemma one_le_prodConst (n : ℕ) : 1 ≤ prodConst n := by
  unfold prodConst
  have h : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 8 := one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  nlinarith

lemma c8_mul {S : Type} {dist : S → ℝ} {t : ℝ} {dom : Set (S → M.G)} {f g : (S → M.G) → ℝ} {K K' : ℝ}
    (hf : C8Bound M T dist t dom f K) (hg : C8Bound M T dist t dom g K') :
    C8Bound M T dist t dom (fun q => f q * g q) (prodConst 2 * (K * K')) := by
  have h := C8Bound.prod (M := M) (T := T) (dist := dist) (t := t) (dom := dom) Finset.univ
    (g := fun b : Bool => if b then f else g) (k := fun b => if b then K else K')
    (fun b _ => by cases b <;> simpa)
  have e : prodConst 2 = 8 ^ 8 * (((Finset.univ : Finset Bool).card : ℝ) + 1) ^ 8 := by simp [prodConst]
  rw [e]
  simpa using h

/-- The site `x` is joined to the origin inside `X` by a path, or by a turn of a path. -/
def Reach (X : Finset LatticeSite) (x : LatticeSite) : Prop :=
  ∃ (g : Fin 8) (y : LatticeSite), squareSym g y = x ∧ (path y).image (squareSym g) ⊆ X

lemma reach_of_path {X : Finset LatticeSite} {x : LatticeSite} (h : path x ⊆ X) : Reach X x :=
  ⟨0, x, rfl, fun z hz => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    exact h hw⟩

/-- Chords from the origin on the domain of a regular error. -/
lemma chord_le_of_small {t : ℝ} (ht : 0 < t) {X : Finset LatticeSite} {q : LatticeSite → M.G}
    (hq : SmallOn M (4 * t) X q) {x : LatticeSite} (hx : Reach X x) :
    M.chordDist (q x) (q (0, 0)) ≤ 4 * t * (1 + latNorm x) := by
  obtain ⟨g, y, rfl, hy⟩ := hx
  have h1 : GoodOn M (4 * t) (path y) fun z => q (squareSym g z) := goodOn_iff.mpr fun u hu v hv huv =>
    goodOn_iff.mp (fun e h1 h2 => (hq e h1 h2).le : GoodOn M (4 * t) X q) _ (hy (Finset.mem_image_of_mem _ hu)) _
      (hy (Finset.mem_image_of_mem _ hv)) (by rw [squareSym_dist]; exact huv)
  have h2 := chord_le_of_path subset_rfl h1
  simp only [sym_zero] at h2
  rw [latNorm_sym]
  exact h2.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-- A common constant for a finite family of matrices. -/
lemma exists_c8_family (hT : IsLieFrame M T) {β : Type} [Fintype β]
    (E : β → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ (b : β) (x : LatticeSite) (X : Finset LatticeSite), Reach X x →
      C8Bound M T latNorm t {q | SmallOn M (4 * t) X q} (rel M (E b) x) (C * t * (1 + latNorm x) ^ 64) := by
  choose C hC h using fun b => exists_c8_rel hT (E b)
  refine ⟨1 + ∑ b, C b, le_add_of_nonneg_right (Finset.sum_nonneg fun b _ => hC b),
    fun t ht ht1 b x X hX => ?_⟩
  refine (h b t ht ht1 x _ fun q hq => chord_le_of_small ht hq hX).weaken subset_rfl ?_
  have h1 : C b ≤ 1 + ∑ b, C b := (Finset.single_le_sum (fun b _ => hC b) (Finset.mem_univ b)).trans
    (le_add_of_nonneg_left zero_le_one)
  have h2 := latNorm_nonneg x
  gcongr

lemma unitSteps_path {e : LatticeSite} (he : e ∈ unitSteps2D) : path e ⊆ latticeBall 1 ∧ latNorm e = 1 := by
  have h1 : len e = 1 := by
    simp only [unitSteps2D, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [len]
  exact ⟨h1 ▸ path_subset_ball e, by rw [latNorm_eq_len, h1, Nat.cast_one]⟩

/-- The compensator `S_0` has size `C t²`. -/
theorem exists_c8_compS (hT : IsLieFrame M T) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ X : Finset LatticeSite, latticeBall 1 ⊆ X →
      C8Bound M T latNorm t {q | SmallOn M (4 * t) X q} (compS M T) (C * t ^ 2) := by
  obtain ⟨C, hC1, hC⟩ := exists_c8_family hT T
  refine ⟨1 + (1 / 4 : ℝ) * (4 * (M.dim * (prodConst 2 * (C * 2 ^ 64) ^ 2))), ?_, fun t ht ht1 X hX => ?_⟩
  · have := one_le_prodConst 2
    exact le_add_of_nonneg_right (by positivity)
  have h1 : ∀ e ∈ unitSteps2D, ∀ a : Fin M.dim, C8Bound M T latNorm t {q | SmallOn M (4 * t) X q}
      (fun q => relCoord M T q e a ^ 2) (prodConst 2 * (C * 2 ^ 64) ^ 2 * t ^ 2) := fun e he a => by
    obtain ⟨h2, h3⟩ := unitSteps_path he
    have h4 := hC t ht ht1 a e X (reach_of_path (h2.trans hX))
    rw [h3] at h4
    refine ((c8_mul h4 h4).congr (by funext q; rw [relCoord_eq_rel, sq])).weaken subset_rfl (le_of_eq ?_)
    ring
  have h5 := (C8Bound.sum unitSteps2D fun e he => C8Bound.sum Finset.univ fun a _ => h1 e he a).const_mul
    (1 / 4 : ℝ)
  refine h5.weaken subset_rfl ?_
  have hcard : unitSteps2D.card = 4 := by decide
  rw [Finset.sum_const, Finset.sum_const, hcard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    nsmul_eq_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), add_mul, one_mul]
  push_cast
  nlinarith [sq_nonneg t]

/-- `S_0` is bounded on all configurations. -/
lemma exists_compS_le (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ q : LatticeSite → M.G, |compS M T q| ≤ C := by
  let b : Fin M.dim → ℝ := fun a => (Real.sqrt (frobNormSq (T a)) * (2 * Real.sqrt M.repDim)) ^ 2
  refine ⟨(1 / 4 : ℝ) * ∑ _e ∈ unitSteps2D, ∑ a, b a, by positivity, fun q => ?_⟩
  unfold compS
  rw [abs_of_nonneg (by positivity)]
  gcongr with e _ a _
  have h := abs_rel_le (M := M) (T a) e q
  rw [← relCoord_eq_rel] at h
  exact sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2

/-- The compensated packet of a family of matrices. -/
noncomputable def packet (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {β : Type} [Fintype β]
    (E : β → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (p : LatticeSite × LatticeSite)
    (q : LatticeSite → M.G) : ℝ :=
  (1 / 8 : ℝ) * ∑ g : Fin 8, ∑ b, rel M (E b) (squareSym g p.1) q * rel M (E b) (squareSym g p.2) q -
    ((p.1.1 * p.2.1 + p.1.2 * p.2.2 : ℤ) : ℝ) * compS M T q

lemma quadPacket_eq (q : LatticeSite → M.G) (p : LatticeSite × LatticeSite) :
    quadPacket M T q p = packet T T p q := rfl

lemma abs_dot_le (p : LatticeSite × LatticeSite) :
    |((p.1.1 * p.2.1 + p.1.2 * p.2.2 : ℤ) : ℝ)| ≤ (1 + latNorm p.1) * (1 + latNorm p.2) := by
  rw [latNorm_eq_len, latNorm_eq_len]
  have h : |p.1.1 * p.2.1 + p.1.2 * p.2.2| ≤ (len p.1 : ℤ) * len p.2 := by
    have h1 : |p.1.1 * p.2.1 + p.1.2 * p.2.2| ≤ |p.1.1| * |p.2.1| + |p.1.2| * |p.2.2| := by
      rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    unfold len
    push_cast
    nlinarith [abs_nonneg p.1.1, abs_nonneg p.1.2, abs_nonneg p.2.1, abs_nonneg p.2.2,
      mul_nonneg (abs_nonneg p.1.1) (abs_nonneg p.2.2), mul_nonneg (abs_nonneg p.1.2) (abs_nonneg p.2.1)]
  have h2 : |((p.1.1 * p.2.1 + p.1.2 * p.2.2 : ℤ) : ℝ)| ≤ (len p.1 : ℝ) * len p.2 := by exact_mod_cast h
  nlinarith [(Nat.cast_nonneg (len p.1) : (0 : ℝ) ≤ len p.1), (Nat.cast_nonneg (len p.2) : (0 : ℝ) ≤ len p.2)]

/-- Size of a pair of sites in the bounds. -/
noncomputable def pairWt (p : LatticeSite × LatticeSite) : ℝ := (1 + latNorm p.1) ^ 64 * (1 + latNorm p.2) ^ 64

lemma one_le_pairWt (p : LatticeSite × LatticeSite) : 1 ≤ pairWt p := by
  have h1 := latNorm_nonneg p.1
  have h2 := latNorm_nonneg p.2
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith))

lemma abs_dot_le_pairWt (p : LatticeSite × LatticeSite) :
    |((p.1.1 * p.2.1 + p.1.2 * p.2.2 : ℤ) : ℝ)| ≤ pairWt p := by
  have h1 := latNorm_nonneg p.1
  have h2 := latNorm_nonneg p.2
  refine (abs_dot_le p).trans ?_
  unfold pairWt
  exact mul_le_mul (le_self_pow₀ (by linarith) (by norm_num)) (le_self_pow₀ (by linarith) (by norm_num))
    (by positivity) (by positivity)

theorem exists_c8_packet (hT : IsLieFrame M T) {β : Type} [Fintype β]
    (E : β → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ (p : LatticeSite × LatticeSite) (X : Finset LatticeSite), latticeBall 1 ⊆ X →
      (∀ g : Fin 8, Reach X (squareSym g p.1) ∧ Reach X (squareSym g p.2)) →
      C8Bound M T latNorm t {q | SmallOn M (4 * t) X q} (packet T E p) (C * t ^ 2 * pairWt p) := by
  obtain ⟨C, hC1, hC⟩ := exists_c8_family hT E
  obtain ⟨C', hC1', hC'⟩ := exists_c8_compS hT
  have hc := one_le_prodConst 2
  refine ⟨(Fintype.card β : ℝ) * (prodConst 2 * C ^ 2) + C', le_add_of_nonneg_of_le (by positivity) hC1',
    fun t ht ht1 p X hX hp => ?_⟩
  have h0 := one_le_pairWt p
  have h1 : ∀ (g : Fin 8) (b : β), C8Bound M T latNorm t {q | SmallOn M (4 * t) X q}
      (fun q => rel M (E b) (squareSym g p.1) q * rel M (E b) (squareSym g p.2) q)
      (prodConst 2 * C ^ 2 * t ^ 2 * pairWt p) := fun g b => by
    have h2 := hC t ht ht1 b _ X (hp g).1
    have h3 := hC t ht ht1 b _ X (hp g).2
    rw [latNorm_sym] at h2 h3
    refine (c8_mul h2 h3).weaken subset_rfl (le_of_eq ?_)
    unfold pairWt
    generalize (1 + latNorm p.1) ^ 64 = u
    generalize (1 + latNorm p.2) ^ 64 = v
    ring
  have h4 := (C8Bound.sum Finset.univ fun g (_ : g ∈ Finset.univ) =>
    C8Bound.sum Finset.univ fun b (_ : b ∈ Finset.univ) => h1 g b).const_mul (1 / 8 : ℝ)
  refine (h4.sub ((hC' t ht ht1 X hX).const_mul _)).weaken subset_rfl ?_
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    nsmul_eq_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), add_mul, add_mul]
  refine add_le_add (le_of_eq (by push_cast; ring)) ?_
  calc |((p.1.1 * p.2.1 + p.1.2 * p.2.2 : ℤ) : ℝ)| * (C' * t ^ 2) ≤ pairWt p * (C' * t ^ 2) := by
        gcongr; exact abs_dot_le_pairWt p
    _ = C' * t ^ 2 * pairWt p := by ring

/-- Products of coordinates of the chart. -/
theorem exists_c8_monomial (hT : IsLieFrame M T) (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ (a : Fin n → Fin M.dim) (r : Fin n → LatticeSite) (X : Finset LatticeSite),
      (∀ i, path (r i) ⊆ X) →
      C8Bound M T latNorm t {q | SmallOn M (4 * t) X q} (fun q => ∏ i, relCoord M T q (r i) (a i))
        (C * t ^ n * ∏ i, (1 + latNorm (r i)) ^ 64) := by
  obtain ⟨C, hC1, hC⟩ := exists_c8_family hT T
  refine ⟨prodConst n * C ^ n, one_le_mul_of_one_le_of_one_le (one_le_prodConst n) (one_le_pow₀ hC1),
    fun t ht ht1 a r X hX => ?_⟩
  have h1 := C8Bound.prod Finset.univ fun i (_ : i ∈ Finset.univ) => hC t ht ht1 (a i) (r i) X (reach_of_path (hX i))
  refine h1.weaken subset_rfl (le_of_eq ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
  unfold prodConst; ring

/-! ### 2. Second derivatives along affine fields -/

/-- Size of the affine field with slopes `A₁`, `A₂`. -/
noncomputable def slopeSq (A₁ A₂ : Fin M.dim → ℝ) : ℝ := ∑ a, (A₁ a ^ 2 + A₂ a ^ 2)

/-- `f` is twice differentiable along the affine field, with second derivative `c`. -/
def AffHess (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (A₁ A₂ : Fin M.dim → ℝ)
    (f : (LatticeSite → M.G) → ℝ) (c : ℝ) : Prop :=
  ContDiffAt ℝ 2 (fun θ => f (affCfg M T A₁ A₂ θ)) 0 ∧ iteratedDeriv 2 (fun θ => f (affCfg M T A₁ A₂ θ)) 0 = c

section

variable {A₁ A₂ : Fin M.dim → ℝ}

lemma AffHess.sum {ι : Type*} (s : Finset ι) {f : ι → (LatticeSite → M.G) → ℝ} {c : ι → ℝ}
    (h : ∀ i ∈ s, AffHess T A₁ A₂ (f i) (c i)) : AffHess T A₁ A₂ (fun q => ∑ i ∈ s, f i q) (∑ i ∈ s, c i) := by
  refine ⟨ContDiffAt.sum fun i hi => (h i hi).1, ?_⟩
  rw [iteratedDeriv_fun_sum fun i hi => (h i hi).1]
  exact Finset.sum_congr rfl fun i hi => (h i hi).2

lemma AffHess.const_mul {f : (LatticeSite → M.G) → ℝ} {c : ℝ} (h : AffHess T A₁ A₂ f c) (k : ℝ) :
    AffHess T A₁ A₂ (fun q => k * f q) (k * c) := by
  refine ⟨contDiffAt_const.mul h.1, ?_⟩
  rw [iteratedDeriv_const_mul_field, h.2]

lemma AffHess.add {f g : (LatticeSite → M.G) → ℝ} {c d : ℝ} (h : AffHess T A₁ A₂ f c)
    (h' : AffHess T A₁ A₂ g d) : AffHess T A₁ A₂ (fun q => f q + g q) (c + d) := by
  refine ⟨h.1.add h'.1, ?_⟩
  rw [iteratedDeriv_fun_add h.1 h'.1, h.2, h'.2]

lemma AffHess.sub {f g : (LatticeSite → M.G) → ℝ} {c d : ℝ} (h : AffHess T A₁ A₂ f c)
    (h' : AffHess T A₁ A₂ g d) : AffHess T A₁ A₂ (fun q => f q - g q) (c - d) := by
  refine ⟨h.1.sub h'.1, ?_⟩
  rw [iteratedDeriv_fun_sub h.1 h'.1, h.2, h'.2]

lemma AffHess.const (k : ℝ) : AffHess T A₁ A₂ (fun _ => k) 0 :=
  ⟨contDiffAt_const, by simp [iteratedDeriv_const]⟩

lemma AffHess.congr {f : (LatticeSite → M.G) → ℝ} {c d : ℝ} (h : AffHess T A₁ A₂ f c) (hc : c = d) :
    AffHess T A₁ A₂ f d := hc ▸ h

/-- Second derivative of a product of functions that vanish at the base point. -/
lemma second_deriv_mul {u v : ℝ → ℝ} (hu : ContDiffAt ℝ 2 u 0) (hv : ContDiffAt ℝ 2 v 0) (hu0 : u 0 = 0)
    (hv0 : v 0 = 0) : iteratedDeriv 2 (fun θ => u θ * v θ) 0 = 2 * deriv u 0 * deriv v 0 := by
  rw [iteratedDeriv_fun_mul hu hv]
  simp [Finset.sum_range_succ, iteratedDeriv_one, hu0, hv0]

/-- First derivative of the chart along the affine field, in the coordinates `B`. -/
noncomputable def slope (A₁ A₂ : Fin M.dim → ℝ) (x : LatticeSite) : Fin M.dim → ℝ :=
  fun a => (x.1 : ℝ) * A₁ a + (x.2 : ℝ) * A₂ a

lemma contDiff_rel_aff (hT : IsLieFrame M T) (B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (x : LatticeSite) :
    ContDiff ℝ 2 fun θ => rel M B x (affCfg M T A₁ A₂ θ) := (contDiff_rel_affine hT B x A₁ A₂).of_le le_top

lemma deriv_rel_aff (hT : IsLieFrame M T) (B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (x : LatticeSite) :
    deriv (fun θ => rel M B x (affCfg M T A₁ A₂ θ)) 0 = frobInner B (lie T (slope A₁ A₂ x)) :=
  deriv_rel_affine hT B x A₁ A₂

lemma rel_aff_zero (B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (x : LatticeSite) :
    rel M B x (affCfg M T A₁ A₂ 0) = 0 := rel_affine_zero B x A₁ A₂

lemma affHess_rel_mul (hT : IsLieFrame M T) (B B' : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (x y : LatticeSite) : AffHess T A₁ A₂ (fun q => rel M B x q * rel M B' y q)
      (2 * (frobInner B (lie T (slope A₁ A₂ x)) * frobInner B' (lie T (slope A₁ A₂ y)))) := by
  have h1 := contDiff_rel_aff (A₁ := A₁) (A₂ := A₂) hT B x
  have h2 := contDiff_rel_aff (A₁ := A₁) (A₂ := A₂) hT B' y
  refine ⟨(h1.mul h2).contDiffAt, ?_⟩
  rw [second_deriv_mul h1.contDiffAt h2.contDiffAt (rel_aff_zero B x) (rel_aff_zero B' y), deriv_rel_aff hT,
    deriv_rel_aff hT]
  ring

lemma affHess_compS (hT : IsLieFrame M T) : AffHess T A₁ A₂ (compS M T) (slopeSq A₁ A₂) := by
  have h1 : AffHess T A₁ A₂ (compS M T) ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, ∑ a : Fin M.dim,
      2 * (frobInner (T a) (lie T (slope A₁ A₂ e)) * frobInner (T a) (lie T (slope A₁ A₂ e)))) := by
    have h2 := (AffHess.sum unitSteps2D fun e _ => AffHess.sum Finset.univ fun a _ =>
      affHess_rel_mul (A₁ := A₁) (A₂ := A₂) hT (T a) (T a) e e).const_mul (1 / 4 : ℝ)
    have h3 : (compS M T) = fun q => (1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, ∑ a,
        rel M (T a) e q * rel M (T a) e q := by
      funext q; unfold compS; simp only [relCoord_eq_rel, sq]
    rw [h3]; exact h2
  refine h1.congr ?_
  simp only [coord_lie hT]
  rw [Finset.sum_comm, Finset.mul_sum]
  unfold slopeSq
  refine Finset.sum_congr rfl fun a _ => ?_
  have hu : unitSteps2D = {(1, 0), (-1, 0), (0, 1), (0, -1)} := rfl
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  unfold slope
  push_cast
  ring

lemma sum_turn_dot (p : LatticeSite × LatticeSite) (a a' b b' : ℝ) :
    ∑ g : Fin 8, (((squareSym g p.1).1 : ℝ) * a + ((squareSym g p.1).2 : ℝ) * a') *
      (((squareSym g p.2).1 : ℝ) * b + ((squareSym g p.2).2 : ℝ) * b') =
      4 * ((p.1.1 * p.2.1 + p.1.2 * p.2.2 : ℤ) : ℝ) * (a * b + a' * b') := by
  rcases p with ⟨⟨x, y⟩, ⟨z, w⟩⟩
  rw [Fin.sum_univ_eight]
  simp only [squareSym]
  push_cast
  ring

/-- The packets have zero affine Hessian. -/
theorem affHess_packet (hT : IsLieFrame M T) {β : Type} [Fintype β]
    (E : β → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hE : ∀ y z : Fin M.dim → ℝ, ∑ b, frobInner (E b) (lie T y) * frobInner (E b) (lie T z) = ∑ a, y a * z a)
    (p : LatticeSite × LatticeSite) : AffHess T A₁ A₂ (packet T E p) 0 := by
  have h1 := ((AffHess.sum Finset.univ fun (g : Fin 8) _ => AffHess.sum Finset.univ fun b _ =>
    affHess_rel_mul (A₁ := A₁) (A₂ := A₂) hT (E b) (E b) (squareSym g p.1) (squareSym g p.2)).const_mul
      (1 / 8 : ℝ)).sub ((affHess_compS (A₁ := A₁) (A₂ := A₂) hT).const_mul
        ((p.1.1 * p.2.1 + p.1.2 * p.2.2 : ℤ) : ℝ))
  refine AffHess.congr h1 ?_
  simp only [← Finset.mul_sum, hE]
  rw [Finset.sum_comm]
  have h2 : ∀ a : Fin M.dim, ∑ g : Fin 8, slope A₁ A₂ (squareSym g p.1) a * slope A₁ A₂ (squareSym g p.2) a =
      4 * ((p.1.1 * p.2.1 + p.1.2 * p.2.2 : ℤ) : ℝ) * (A₁ a * A₁ a + A₂ a * A₂ a) := fun a =>
    sum_turn_dot p (A₁ a) (A₂ a) (A₁ a) (A₂ a)
  simp only [h2, ← Finset.mul_sum]
  unfold slopeSq
  simp only [sq]
  ring

/-- Products of three or more coordinates of the chart have zero affine Hessian. -/
theorem affHess_monomial (hT : IsLieFrame M T) {n : ℕ} (hn : 3 ≤ n) (a : Fin n → Fin M.dim)
    (r : Fin n → LatticeSite) : AffHess T A₁ A₂ (fun q => ∏ i, relCoord M T q (r i) (a i)) 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 + 1 + 1 := ⟨n - 3, by omega⟩
  let u : Fin (k + 1 + 1 + 1) → ℝ → ℝ := fun i θ => rel M (T (a i)) (r i) (affCfg M T A₁ A₂ θ)
  have hu : ∀ i, ContDiff ℝ 2 (u i) := fun i => contDiff_rel_aff hT _ _
  have hu0 : ∀ i, u i 0 = 0 := fun i => rel_aff_zero _ _
  have h1 : (fun θ => ∏ i, relCoord M T (affCfg M T A₁ A₂ θ) (r i) (a i)) =
      fun θ => u 0 θ * (u 1 θ * ∏ i : Fin (k + 1), u i.succ.succ θ) := by
    funext θ
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]; rfl
  have h2 : ContDiff ℝ 2 fun θ => ∏ i : Fin (k + 1), u i.succ.succ θ := contDiff_prod fun i _ => hu _
  have h3 : (fun θ => ∏ i : Fin (k + 1), u i.succ.succ θ) 0 = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ 0) (hu0 _)
  have h4 : ContDiff ℝ 2 fun θ => u 1 θ * ∏ i : Fin (k + 1), u i.succ.succ θ := (hu 1).mul h2
  refine ⟨?_, ?_⟩
  · simp only [h1]; exact ((hu 0).mul h4).contDiffAt
  · simp only [h1]
    rw [second_deriv_mul (hu 0).contDiffAt h4.contDiffAt (hu0 0) (by simp only [hu0, zero_mul])]
    have h5 : deriv (fun θ => u 1 θ * ∏ i : Fin (k + 1), u i.succ.succ θ) 0 = 0 := by
      have h6 := ((hu 1).differentiable (by norm_num)).differentiableAt (x := 0)
      have h7 := (h2.differentiable (by norm_num)).differentiableAt (x := 0)
      have h8 : ∏ i : Fin (k + 1), u i.succ.succ 0 = 0 := h3
      rw [deriv_fun_mul h6 h7, hu0, h8]; ring
    rw [h5, mul_zero]

lemma frame_basis (hT : IsLieFrame M T) (y z : Fin M.dim → ℝ) :
    ∑ b, frobInner (T b) (lie T y) * frobInner (T b) (lie T z) = ∑ a, y a * z a := by
  simp only [coord_lie hT]

lemma unit_basis {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    ∑ k, frobInner (unitMat N k) X * frobInner (unitMat N k) Y = frobInner X Y := by
  have h1 : ∀ k (Z : Matrix (Fin N) (Fin N) ℂ), frobInner (unitMat N k) Z = coordMat Z k := by
    rintro ⟨i, j, b⟩ Z
    unfold frobInner unitMat coordMat
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single j (fun c _ hc => Finset.sum_eq_zero fun d _ => by simp [Ne.symm hc])
      (fun h => absurd (Finset.mem_univ j) h),
      Finset.sum_eq_single i (fun d _ hd => by simp [Ne.symm hd]) (fun h => absurd (Finset.mem_univ i) h)]
    cases b <;> simp
  simp only [h1]
  conv_rhs => rw [eq_sum_unitMat Y, frobInner_sum_right']
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [frobInner_smul_right', frobInner_symm' X, h1, mul_comm]

lemma unit_basis_lie (hT : IsLieFrame M T) (y z : Fin M.dim → ℝ) :
    ∑ b, frobInner (unitMat M.repDim b) (lie T y) * frobInner (unitMat M.repDim b) (lie T z) =
      ∑ a, y a * z a := by
  rw [unit_basis, frobInner_lie_lie hT]

end

end Extract

end PCMMassGap
