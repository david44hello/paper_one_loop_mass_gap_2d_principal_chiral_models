-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitKin30B
import Mathlib

/-!
# Section 3, the canonical orbit: relative logarithm and polynomial curves

`exists_rel_log`: near the identity `exp u exp (-v) = exp W(u, v)` with a smooth `W`, which has Taylor polynomials in `(u, v)`. This is used
to move the coarse field to the value zero at the anchor. `powSpan` is the space of polynomials in one variable with given
powers. It is closed under pointwise limits.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

/-! ### 1. Relative logarithm -/

section RelLog

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

lemma eq_of_frobNormSq_sub {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ} (h : frobNormSq (A - B) ≤ 0) : A = B := by
  have h1 : frobNormSq (A - B) = ∑ k, matCoord (A - B) k * matCoord (A - B) k := UM.frobInner_eq_matCoord _ _
  rw [h1] at h
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg (matCoord (A - B) k)).mp
    (le_antisymm h (Finset.sum_nonneg fun k _ => mul_self_nonneg _))
  rw [← sub_eq_zero, ← matOf_matCoord (A - B)]
  have h3 : matCoord (A - B) = 0 := funext fun k => mul_self_eq_zero.mp (h2 k (Finset.mem_univ k))
  rw [h3, matOf_zero]

lemma rho_proj_rho {L : ℕ} (spec : GroupObsSpec M L) (g : M.G) : M.ρ (spec.proj (M.ρ g)) = M.ρ g := by
  have h0 : frobNormSq (M.ρ g - M.ρ g) = 0 := by rw [sub_self]; unfold frobNormSq frobInner; simp
  have h1 := spec.proj_nearest (M.ρ g) ⟨g, by rw [h0]; exact pow_pos spec.hδ_pos 2⟩ g
  rw [h0] at h1
  exact (eq_of_frobNormSq_sub h1).symm

/-- Two copies of the coordinates of one site. -/
abbrev TwoL (d : ℕ) := Fin d ⊕ Fin d

lemma expMat_neg_oc (hT : IsLieFrame M T) (x : Fin M.dim → ℝ) : (expMat T x)ᴴ = expMat T fun a => -x a := by
  unfold expMat
  rw [← Matrix.exp_conjTranspose]
  congr 1
  unfold lieElt
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.conjTranspose_smul, hT.skew, Complex.star_def, Complex.conj_ofReal]
  push_cast; rw [smul_neg, neg_smul]

/-- **Relative logarithm** with its Taylor polynomials of degree at most six. -/
theorem exists_rel_log (hT : IsLieFrame M T) {L : ℕ} (spec : GroupObsSpec M L) :
    ∃ (W : (TwoL M.dim → ℝ) → Fin M.dim → ℝ) (P : Fin M.dim → ℕ → Fam (TwoL M.dim)) (B r : ℝ), 0 ≤ B ∧ 0 < r ∧ r ≤ 1 ∧
      (∀ a, TayAt 0 (fun _ => 1) 6 r B (fun ζ => (W ζ a, W ζ a)) (P a)) ∧
      (∀ ζ : TwoL M.dim → ℝ, (∀ x, |ζ x| ≤ r) →
        expMat T (W ζ) = expMat T (fun a => ζ (.inl a)) * (expMat T fun a => ζ (.inr a))ᴴ) ∧
      ∀ x : Fin M.dim → ℝ, W (Sum.elim x x) = 0 := by
  obtain ⟨ψ, hψ, hψ0, hψe⟩ := exists_proj_chart M hT spec
  -- the matrix coordinates of the relative spin
  let Φ : Frame Unit (TwoL M.dim) := ⟨fun _ => 0, fun _ _ => 1, fun _ => le_rfl, fun _ _ => le_rfl⟩
  let m : (TwoL M.dim → ℝ) → MatIdx M.repDim → ℝ := fun ζ =>
    matCoord (expMat T (fun a => ζ (.inl a)) * (expMat T fun a => ζ (.inr a))ᴴ - 1)
  have hexp : ∀ (ι : Fin M.dim → TwoL M.dim), UM Φ 6 fun _ ζ =>
      (expMat T fun a => ζ (ι a), expMat T fun a => ζ (ι a)) := fun ι k =>
    UT.comp (hasPoly_expMat T 6 k) (fun a => UT.leg (K := 1) (by norm_num) (l := fun _ : Unit => ι a)
      fun _ => le_rfl) fun a x => rfl
  have hm : UM Φ 6 fun _ ζ => (expMat T (fun a => ζ (.inl a)) * (expMat T fun a => ζ (.inr a))ᴴ - 1,
      expMat T (fun a => ζ (.inl a)) * (expMat T fun a => ζ (.inr a))ᴴ - 1) :=
    ((hexp Sum.inl).mul (hexp Sum.inr).conjTranspose).sub (UM.const (1 : MatM M))
  have hm0 : m (fun _ => 0) = 0 := by
    have h1 : expMat T (fun _ : Fin M.dim => (0 : ℝ)) = 1 := expMat_zero T
    funext k
    change matCoord (expMat T (fun _ => (0 : ℝ)) * (expMat T fun _ => (0 : ℝ))ᴴ - 1) k = 0
    rw [h1, Matrix.conjTranspose_one, Matrix.mul_one, sub_self]
    unfold matCoord; split_ifs <;> simp
  let W : (TwoL M.dim → ℝ) → Fin M.dim → ℝ := fun ζ => ψ (m ζ)
  have hW : ∀ a, UT Φ 6 fun _ ζ => (W ζ a, W ζ a) := fun a => by
    have hψa : HasPoly 6 fun x => ψ x a := by
      refine hasPoly_of_contDiffAt ?_
      exact ((contDiffAt_pi.mp hψ) a).of_le (WithTop.coe_le_coe.mpr le_top)
    exact UT.comp hψa (fun k => hm k) fun k _ => by
      have := congrFun hm0 k
      exact Prod.ext this this
  choose B r hB hr hr1 hTay using hW
  -- near zero the chart is valid
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hψe
  have hmcont : ContinuousAt m (fun _ => 0) := by
    have h1 : Continuous m := by
      refine continuous_pi fun k => ?_
      have h2 : Continuous fun ζ : TwoL M.dim → ℝ =>
          expMat T (fun a => ζ (.inl a)) * (expMat T fun a => ζ (.inr a))ᴴ - 1 := by
        have h3 : Continuous (expMat T) := by
          let _ := Matrix.linftyOpNormedRing (n := Fin M.repDim) (α := ℂ)
          let _ := Matrix.linftyOpNormedAlgebra (n := Fin M.repDim) (R := ℝ) (α := ℂ)
          exact (contDiff_expMat T).continuous
        exact ((h3.comp (continuous_pi fun a => continuous_apply _)).matrix_mul
          (h3.comp (continuous_pi fun a => continuous_apply _)).matrix_conjTranspose).sub continuous_const
      have h4 : ∀ i j, Continuous fun ζ : TwoL M.dim → ℝ =>
          (expMat T (fun a => ζ (.inl a)) * (expMat T fun a => ζ (.inr a))ᴴ - 1) i j := fun i j => h2.matrix_elem i j
      change Continuous fun ζ => matCoord _ k
      unfold matCoord
      split_ifs
      · exact Complex.continuous_im.comp (h4 _ _)
      · exact Complex.continuous_re.comp (h4 _ _)
    exact h1.continuousAt
  have hev : ∀ᶠ ζ in nhds (fun _ => 0 : TwoL M.dim → ℝ), m ζ ∈ Metric.ball (0 : MatIdx M.repDim → ℝ) ε := by
    refine hmcont.eventually ?_
    rw [hm0]; exact Metric.ball_mem_nhds _ hε
  obtain ⟨r', hr', hball'⟩ := Metric.eventually_nhds_iff_ball.mp hev
  obtain ⟨r₀, hr₀, hr₀le⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ a, r₀ ≤ r a :=
    ⟨Finset.univ.inf' ⟨⟨0, M.dim_pos⟩, Finset.mem_univ _⟩ r, (Finset.lt_inf'_iff _).mpr fun a _ => hr a,
      fun a => Finset.inf'_le _ (Finset.mem_univ a)⟩
  have hBle : ∀ a, B a ≤ ∑ a, B a := fun a => Finset.single_le_sum (fun a _ => hB a) (Finset.mem_univ a)
  choose P hP using fun a => hTay a ()
  refine ⟨W, P, ∑ a, B a, min r₀ (min 1 (r' / 2)), Finset.sum_nonneg fun a _ => hB a,
    lt_min hr₀ (lt_min one_pos (half_pos hr')), (min_le_right _ _).trans (min_le_left _ _),
    fun a => (hP a).mono (hBle a) ((min_le_left _ _).trans (hr₀le a)), fun ζ hζ => ?_, fun x => ?_⟩
  · have h1 : ζ ∈ Metric.ball (fun _ => 0 : TwoL M.dim → ℝ) r' := by
      rw [mem_ball_iff_norm]
      have h2 : ‖ζ - fun _ => 0‖ ≤ r' / 2 := (pi_norm_le_iff_of_nonneg (half_pos hr').le).mpr fun x => by
        rw [Pi.sub_apply, sub_zero, Real.norm_eq_abs]
        exact (hζ x).trans ((min_le_right _ _).trans (min_le_right _ _))
      linarith
    have h3 := (hball _ (hball' ζ h1)).1
    change expMat T (ψ (m ζ)) = _
    rw [← h3]
    have h4 : (1 : MatM M) + matOf (m ζ) = expMat T (fun a => ζ (.inl a)) * (expMat T fun a => ζ (.inr a))ᴴ := by
      change 1 + matOf (matCoord _) = _
      rw [matOf_matCoord]; abel
    rw [h4]
    have h5 : expMat T (fun a => ζ (.inl a)) * (expMat T fun a => ζ (.inr a))ᴴ =
        M.ρ (expG M T (fun a => ζ (.inl a)) * (expG M T fun a => ζ (.inr a))⁻¹) := by
      rw [map_mul, rho_inv_oc, hT.rho_expG_eq, hT.rho_expG_eq]
    rw [h5, rho_proj_rho]
  · have h1 : m (Sum.elim x x) = 0 := by
      have h2 : expMat T x * (expMat T x)ᴴ = 1 := by
        rw [← hT.rho_expG_eq]; exact mul_rho_conjTranspose_oc M _
      funext k
      change matCoord (expMat T x * (expMat T x)ᴴ - 1) k = 0
      rw [h2, sub_self]; unfold matCoord; split_ifs <;> simp
    change ψ (m (Sum.elim x x)) = 0
    rw [h1, hψ0]

end RelLog

/-! ### 2. Polynomials in one variable -/

/-- Polynomials with powers between `a` and `N`, as functions. -/
def powSpan (a N : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ (Set.range fun i : {i // i ∈ Finset.Icc a N} => fun t : ℝ => t ^ (i : ℕ))

lemma mem_powSpan {a N : ℕ} {f : ℝ → ℝ} : f ∈ powSpan a N ↔ ∃ c : ℕ → ℝ, ∀ t, f t = ∑ i ∈ Finset.Icc a N, t ^ i * c i := by
  unfold powSpan
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun i => if hi : i ∈ Finset.Icc a N then c ⟨i, hi⟩ else 0, fun t => ?_⟩
    rw [Finset.sum_apply, ← Finset.sum_coe_sort (Finset.Icc a N)]
    refine Finset.sum_congr rfl fun i _ => ?_
    change c i * t ^ (i : ℕ) = t ^ (i : ℕ) * (if hi : (i : ℕ) ∈ Finset.Icc a N then c ⟨i, hi⟩ else 0)
    rw [dite_eq_left i.2]
    exact mul_comm _ _
  · rintro ⟨c, hc⟩
    refine ⟨fun i => c i, funext fun t => ?_⟩
    rw [hc, Finset.sum_apply, ← Finset.sum_coe_sort (Finset.Icc a N)]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

/-- The space is closed under pointwise limits. -/
lemma powSpan_closed (a N : ℕ) : IsClosed (powSpan a N : Set (ℝ → ℝ)) := by
  have : FiniteDimensional ℝ (powSpan a N) := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  exact Submodule.closed_of_finiteDimensional _

lemma powSpan_of_tendsto {a N : ℕ} {ι : Type} {F : Filter ι} [F.NeBot] {f : ι → ℝ → ℝ} {f₀ : ℝ → ℝ}
    (hf : ∀ i, f i ∈ powSpan a N) (hlim : ∀ t, Filter.Tendsto (fun i => f i t) F (nhds (f₀ t))) : f₀ ∈ powSpan a N :=
  (powSpan_closed a N).mem_of_tendsto (tendsto_pi_nhds.mpr hlim) (Filter.Eventually.of_forall hf)

lemma powSpan_mono {a a' N N' : ℕ} (ha : a' ≤ a) (hN : N ≤ N') : powSpan a N ≤ powSpan a' N' :=
  Submodule.span_mono fun f ⟨i, hi⟩ => ⟨⟨i, by
    have := Finset.mem_Icc.mp i.2; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, hi⟩

lemma powSpan_pow {a N i : ℕ} (ha : a ≤ i) (hN : i ≤ N) (c : ℝ) : (fun t : ℝ => t ^ i * c) ∈ powSpan a N := by
  refine mem_powSpan.mpr ⟨fun j => if j = i then c else 0, fun t => ?_⟩
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' (Finset.Icc a N) i, ite_eq_left (Finset.mem_Icc.mpr ⟨ha, hN⟩)]

lemma powSpan_mul {a a' N N' : ℕ} {f g : ℝ → ℝ} (hf : f ∈ powSpan a N) (hg : g ∈ powSpan a' N') :
    (fun t => f t * g t) ∈ powSpan (a + a') (N + N') := by
  obtain ⟨c, hc⟩ := mem_powSpan.mp hf
  obtain ⟨d, hd⟩ := mem_powSpan.mp hg
  have h1 : (fun t => f t * g t) = ∑ i ∈ Finset.Icc a N, ∑ j ∈ Finset.Icc a' N', fun t : ℝ => t ^ (i + j) * (c i * d j) := by
    funext t
    rw [hc, hd, Finset.sum_mul_sum]
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [pow_add]; ring
  rw [h1]
  refine Submodule.sum_mem _ fun i hi => Submodule.sum_mem _ fun j hj => ?_
  have h2 := Finset.mem_Icc.mp hi
  have h3 := Finset.mem_Icc.mp hj
  exact powSpan_pow (by omega) (by omega) _

/-- A polynomial of order `a` at zero has no lower powers. -/
lemma powSpan_of_order {a N : ℕ} {f : ℝ → ℝ} (hf : f ∈ powSpan 0 N) {C t₀ : ℝ} (ht₀ : 0 < t₀)
    (h : ∀ t, 0 < t → t ≤ t₀ → |f t| ≤ C * t ^ a) : f ∈ powSpan a N := by
  obtain ⟨c, hc⟩ := mem_powSpan.mp hf
  have hr : ∀ t, f t = ∑ i ∈ Finset.range (N + 1), t ^ i * c i := fun t => by
    rw [hc]; congr 1; ext i; simp [Nat.lt_succ_iff]
  have h1 := coeffs_zero_of_order (J := N) (k := a) c ht₀ (C := C) fun t ht htt => by rw [← hr]; exact h t ht htt
  refine mem_powSpan.mpr ⟨c, fun t => ?_⟩
  rw [hc]
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc (Nat.zero_le a) le_rfl) fun i hi hni => ?_
  have h2 := Finset.mem_Icc.mp hi
  rw [h1 i (by by_contra hge; exact hni (Finset.mem_Icc.mpr ⟨by omega, h2.2⟩)) h2.2, mul_zero]

/-- Order of a polynomial without low powers. -/
lemma powSpan_order {a N : ℕ} {f : ℝ → ℝ} (hf : f ∈ powSpan a N) : ∃ C : ℝ, ∀ t, 0 < t → t ≤ 1 → |f t| ≤ C * t ^ a := by
  obtain ⟨c, hc⟩ := mem_powSpan.mp hf
  refine ⟨∑ i ∈ Finset.Icc a N, |c i|, fun t ht ht1 => ?_⟩
  rw [hc, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_of_nonneg (pow_nonneg ht.le _), mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht1 (Finset.mem_Icc.mp hi).1) (abs_nonneg _)

end PCMMassGap
