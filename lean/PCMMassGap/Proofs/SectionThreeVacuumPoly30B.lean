-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumData30B
import Mathlib

/-!
# Section 3, the vacuum part: expansions with polynomial coefficients

* `ExpandsTo.unique`: the coefficients of an expansion are unique.
* `poly_jet`: polynomials of bounded degree that are small on the unit cube have small derivatives on every
  ball. The constant depends on the number of variables, on the degree and on the radius.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open Filter Classical

/-! ### 1. Uniqueness -/

/-- A polynomial of degree four that is `o(g⁴)` at `0+` vanishes. -/
lemma coeff_eq_zero_of_isLittleO {c : Fin 5 → ℝ}
    (h : (fun g : ℝ => ∑ k : Fin 5, c k * g ^ (k : ℕ)) =o[nhdsWithin 0 (Set.Ioi 0)] fun g : ℝ => g ^ 4) : c = 0 := by
  have hz : Tendsto (fun g : ℝ => g) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hpos : ∀ᶠ g : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < g := eventually_mem_nhdsWithin
  -- the leading coefficients vanish one after another
  have step : ∀ n : ℕ, n ≤ 5 → ∀ k : Fin 5, (k : ℕ) < n → c k = 0 := by
    intro n
    induction n with
    | zero => intro _ k hk; omega
    | succ n ih =>
      intro hn k hk
      have ih' := ih (by omega)
      rcases Nat.lt_or_ge (k : ℕ) n with h1 | h1
      · exact ih' k h1
      · have hkn : (k : ℕ) = n := by omega
        -- divide by `g^n`
        have h2 : Tendsto (fun g : ℝ => (∑ j : Fin 5, c j * g ^ (j : ℕ)) / g ^ n)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          have h3 : (fun g : ℝ => g ^ 4) =O[nhdsWithin 0 (Set.Ioi 0)] fun g : ℝ => g ^ n := by
            refine Asymptotics.IsBigO.of_bound 1 ?_
            filter_upwards [hpos, hz.eventually (gt_mem_nhds (zero_lt_one))] with g hg hg1
            rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
            exact pow_le_pow_of_le_one hg.le hg1.le (by omega)
          exact (h.trans_isBigO h3).tendsto_div_nhds_zero
        have h4 : Tendsto (fun g : ℝ => ∑ j : Fin 5, if (j : ℕ) < n then 0 else c j * g ^ ((j : ℕ) - n))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ j : Fin 5, if (j : ℕ) < n then 0 else c j * 0 ^ ((j : ℕ) - n))) := by
          refine tendsto_finsetSum _ fun j _ => ?_
          split_ifs
          · exact tendsto_const_nhds
          · exact (hz.pow _).const_mul _
        have h5 : (fun g : ℝ => (∑ j : Fin 5, c j * g ^ (j : ℕ)) / g ^ n) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
            fun g : ℝ => ∑ j : Fin 5, if (j : ℕ) < n then 0 else c j * g ^ ((j : ℕ) - n) := by
          filter_upwards [hpos] with g hg
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs with h6
          · rw [ih' j h6, zero_mul, zero_div]
          · rw [mul_div_assoc, pow_sub₀ g hg.ne' (by omega), div_eq_mul_inv]
        have h6 := tendsto_nhds_unique (h2.congr' h5) h4
        have h7 : (∑ j : Fin 5, if (j : ℕ) < n then 0 else c j * (0 : ℝ) ^ ((j : ℕ) - n)) = c k := by
          rw [Finset.sum_eq_single k]
          · rw [ite_eq_right (by omega), hkn, Nat.sub_self, pow_zero, mul_one]
          · intro j _ hj
            split_ifs with h8
            · rfl
            · rw [zero_pow, mul_zero]
              intro h9
              exact hj (Fin.ext (by omega))
          · exact fun h8 => absurd (Finset.mem_univ _) h8
        rw [← h7, ← h6]
  funext k
  exact step 5 le_rfl k k.2

/-- The coefficients of an expansion are unique. -/
theorem ExpandsTo.unique {f : ℝ → ℝ} {c c' : Fin 5 → ℝ} (h : ExpandsTo f c) (h' : ExpandsTo f c') : c = c' := by
  have h1 : (fun g : ℝ => ∑ k : Fin 5, (c' - c) k * g ^ (k : ℕ)) =o[nhdsWithin 0 (Set.Ioi 0)]
      fun g : ℝ => g ^ 4 := by
    refine (h.sub h').congr_left fun g => ?_
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  exact (sub_eq_zero.mp (coeff_eq_zero_of_isLittleO h1)).symm

lemma ExpandsTo.sub {f f' : ℝ → ℝ} {c c' : Fin 5 → ℝ} (h : ExpandsTo f c) (h' : ExpandsTo f' c') :
    ExpandsTo (fun g => f g - f' g) (c - c') := by
  refine (Asymptotics.IsLittleO.sub h h').congr_left fun g => ?_
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

/-! ### 2. Small polynomials -/

variable {ι : Type} [Fintype ι]

/-- A polynomial that vanishes on the unit cube is zero. -/
lemma poly_eq_zero_of_cube {p : MvPolynomial ι ℝ} (h : ∀ x : ι → ℝ, (∀ i, |x i| ≤ 1) → p.eval x = 0) : p = 0 := by
  refine MvPolynomial.funext_set (fun _ : ι => Set.Icc (0 : ℝ) 1)
    (fun _ => Set.Icc_infinite zero_lt_one) fun x hx => ?_
  rw [map_zero]
  refine h x fun i => ?_
  have h1 := hx i (Set.mem_univ i)
  rw [abs_le]
  exact ⟨by linarith [h1.1], h1.2⟩

/-- Monomials of degree at most `N`. -/
noncomputable def lowMono (ι : Type) [Fintype ι] (N : ℕ) : Finset (ι →₀ ℕ) :=
  (Finset.range (N + 1)).biUnion fun n => Finset.finsuppAntidiag Finset.univ n

lemma mem_lowMono {N : ℕ} {p : MvPolynomial ι ℝ} (hp : p.totalDegree ≤ N) {m : ι →₀ ℕ} (hm : m ∈ p.support) :
    m ∈ lowMono ι N := by
  have h1 := MvPolynomial.le_totalDegree hm
  refine Finset.mem_biUnion.mpr ⟨m.sum fun _ e => e, Finset.mem_range.mpr (by omega), ?_⟩
  rw [Finset.mem_finsuppAntidiag]
  exact ⟨by rw [Finsupp.sum_fintype _ _ fun _ => rfl], Finset.subset_univ _⟩

lemma exists_bound_of_finiteDim {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (ψ : F →ₗ[ℝ] ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |ψ x| ≤ C * ‖x‖ :=
  ⟨‖LinearMap.toContinuousLinearMap ψ‖, norm_nonneg _, fun x => (LinearMap.toContinuousLinearMap ψ).le_opNorm x⟩

/-- A linear form on a finite-dimensional space is bounded by the norm of any injective image. -/
lemma exists_form_bound {W F : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ev : W →ₗ[ℝ] F) (hinj : Function.Injective ev) (φ : W →ₗ[ℝ] ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w, |φ w| ≤ C * ‖ev w‖ := by
  obtain ⟨C, h0, h1⟩ := exists_bound_of_finiteDim
    (φ.comp (LinearEquiv.ofInjective ev hinj).symm.toLinearMap)
  refine ⟨C, h0, fun w => ?_⟩
  have h2 := h1 (LinearEquiv.ofInjective ev hinj w)
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h2
  exact h2

/-- Coefficients are bounded by the size on the unit cube. -/
lemma exists_coeff_bound (ι : Type) [Fintype ι] (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p : MvPolynomial ι ℝ,
    p.totalDegree ≤ N → ∀ η : ℝ, 0 ≤ η → (∀ x : ι → ℝ, (∀ i, |x i| ≤ 1) → |p.eval x| ≤ η) →
      ∀ m, |p.coeff m| ≤ C * η := by
  let W := MvPolynomial.restrictTotalDegree ι ℝ N
  let Cube : Set (ι → ℝ) := Set.univ.pi fun _ => Set.Icc (-1) 1
  have hK : CompactSpace Cube := isCompact_iff_compactSpace.mp (isCompact_univ_pi fun _ => isCompact_Icc)
  let ev : W →ₗ[ℝ] BoundedContinuousFunction Cube ℝ :=
    { toFun := fun p => BoundedContinuousFunction.mkOfCompact
        ⟨fun x => p.1.eval x.1, (MvPolynomial.continuous_eval p.1).comp continuous_subtype_val⟩
      map_add' := fun p q => by ext x; simp
      map_smul' := fun c p => by ext x; simp }
  have hcube : ∀ x : ι → ℝ, (∀ i, |x i| ≤ 1) → x ∈ Cube := fun x hx i _ => abs_le.mp (hx i)
  have hinj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    refine Subtype.ext (poly_eq_zero_of_cube fun x hx => ?_)
    exact congrArg (fun f : BoundedContinuousFunction Cube ℝ => f ⟨x, hcube x hx⟩) hp
  have hψ : ∀ m : ι →₀ ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ q : W, |q.1.coeff m| ≤ C * ‖ev q‖ := fun m =>
    exists_form_bound ev hinj
      { toFun := fun q => q.1.coeff m
        map_add' := fun q q' => by simp
        map_smul' := fun c q => by simp }
  choose φ hφ0 hφ using hψ
  refine ⟨∑ m ∈ lowMono ι N, φ m, Finset.sum_nonneg fun m _ => hφ0 m, fun p hp η hη h m => ?_⟩
  by_cases hm : m ∈ p.support
  swap
  · rw [MvPolynomial.notMem_support_iff.mp hm, abs_zero]
    exact mul_nonneg (Finset.sum_nonneg fun m _ => hφ0 m) hη
  let p' : W := ⟨p, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hp⟩
  have h1 := hφ m p'
  have h2 : ‖ev p'‖ ≤ η := (BoundedContinuousFunction.norm_le hη).mpr fun x =>
    h x.1 fun i => abs_le.mpr (x.2 i (Set.mem_univ i))
  refine h1.trans (mul_le_mul ?_ h2 (norm_nonneg _) (Finset.sum_nonneg fun m _ => hφ0 m))
  exact Finset.single_le_sum (f := φ) (fun m _ => hφ0 m) (mem_lowMono hp hm)

/-! ### 3. Derivatives -/

section Jet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E}

lemma JetLe.mono {f : E → ℝ} {K K' : ℝ} (h : JetLe D K f) (hK : K ≤ K') : JetLe D K' f := fun y hy =>
  ⟨(h y hy).1, fun k hk => ((h y hy).2 k hk).trans hK⟩

lemma JetLe.subset {D' : Set E} {f : E → ℝ} {K : ℝ} (h : JetLe D K f) (hD : D' ⊆ D) : JetLe D' K f :=
  fun y hy => h y (hD hy)

lemma JetLe.congr {f f' : E → ℝ} {K : ℝ} (h : JetLe D K f) (hf : ∀ y, f' y = f y) : JetLe D K f' := by
  rwa [show f' = f from funext hf]

lemma JetLe.add {f g : E → ℝ} {K K' : ℝ} (h : JetLe D K f) (h' : JetLe D K' g) :
    JetLe D (K + K') fun y => f y + g y := by
  intro y hy
  refine ⟨(h y hy).1.add (h' y hy).1, fun k hk => ?_⟩
  have hk' : ((k : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hk
  have h1 := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := k) (x := y) (f := f) (g := g)
    ((h y hy).1.of_le hk') ((h' y hy).1.of_le hk')
  change ‖iteratedFDeriv ℝ k (f + g) y‖ ≤ _
  rw [h1]
  exact (norm_add_le _ _).trans (add_le_add ((h y hy).2 k hk) ((h' y hy).2 k hk))

lemma JetLe.const_mul {f : E → ℝ} {K : ℝ} (h : JetLe D K f) (c : ℝ) : JetLe D (|c| * K) fun y => c * f y := by
  intro y hy
  refine ⟨contDiffAt_const.mul (h y hy).1, fun k hk => ?_⟩
  have hk' : ((k : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hk
  have h1 := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := k) (a := c) (x := y) ((h y hy).1.of_le hk')
  change ‖iteratedFDeriv ℝ k (c • f) y‖ ≤ _
  rw [h1, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((h y hy).2 k hk) (abs_nonneg c)

lemma JetLe.zero : JetLe D 0 fun _ : E => (0 : ℝ) := by
  intro y _
  refine ⟨contDiffAt_const, fun k _ => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [norm_iteratedFDeriv_zero, norm_zero]
  · rw [iteratedFDeriv_const_of_ne hk.ne']
    simp

lemma JetLe.sum {κ : Type*} (s : Finset κ) {f : κ → E → ℝ} {K : κ → ℝ} (h : ∀ i ∈ s, JetLe D (K i) (f i)) :
    JetLe D (∑ i ∈ s, K i) fun y => ∑ i ∈ s, f i y := by
  induction s using Finset.induction_on with
  | empty => simpa using JetLe.zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A smooth function on a finite-dimensional space has bounded derivatives on every ball. -/
lemma exists_jetLe [FiniteDimensional ℝ E] {f : E → ℝ} (hf : ContDiff ℝ 8 f) (r : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ JetLe (Metric.ball 0 r) K f := by
  have h1 : ∀ k ∈ Finset.range 9, ∃ K : ℝ, 0 ≤ K ∧ ∀ y ∈ Metric.closedBall (0 : E) r,
      ‖iteratedFDeriv ℝ k f y‖ ≤ K := by
    intro k hk
    have hk' : ((k : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast (Finset.mem_range_succ_iff.mp hk)
    obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : E) r).exists_bound_of_continuousOn
      (hf.continuous_iteratedFDeriv hk').continuousOn
    exact ⟨max K 0, le_max_right _ _, fun y hy => (hK y hy).trans (le_max_left _ _)⟩
  choose! K hK0 hK using h1
  refine ⟨∑ k ∈ Finset.range 9, K k, Finset.sum_nonneg hK0, fun y hy => ⟨hf.contDiffAt, fun k hk => ?_⟩⟩
  have hk' : k ∈ Finset.range 9 := Finset.mem_range.mpr (by omega)
  exact (hK k hk' y (Metric.ball_subset_closedBall hy)).trans (Finset.single_le_sum hK0 hk')

end Jet

/-- **Small polynomials have small derivatives.** -/
theorem poly_jet (B : Type) [Fintype B] (d N : ℕ) (r : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ p : MvPolynomial (B × Fin d) ℝ, p.totalDegree ≤ N → ∀ η : ℝ, 0 ≤ η →
      (∀ y : B → Fin d → ℝ, (∀ x a, |y x a| ≤ 1) → |p.eval fun i => y i.1 i.2| ≤ η) →
      JetLe (Metric.ball 0 r) (C * η) fun y : B → Fin d → ℝ => p.eval fun i => y i.1 i.2 := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_coeff_bound (B × Fin d) N
  let mono : (B × Fin d →₀ ℕ) → (B → Fin d → ℝ) → ℝ := fun m y => ∏ i ∈ m.support, y i.1 i.2 ^ m i
  have hmono : ∀ m, ContDiff ℝ 8 (mono m) := fun m =>
    contDiff_prod fun i _ => ((contDiff_apply_apply ℝ i.1 i.2).pow (m i))
  choose K hK0 hK using fun m => exists_jetLe (hmono m) r
  refine ⟨C₁ * ∑ m ∈ lowMono (B × Fin d) N, K m, mul_nonneg hC₁ (Finset.sum_nonneg fun m _ => hK0 m),
    fun p hp η hη h => ?_⟩
  have h2 := h1 p hp η hη fun x hx => h (fun a b => x (a, b)) fun a b => hx (a, b)
  have h3 : (fun y : B → Fin d → ℝ => p.eval fun i => y i.1 i.2) =
      fun y => ∑ m ∈ p.support, p.coeff m * mono m y := by
    funext y
    rw [MvPolynomial.eval_eq]
  rw [h3]
  refine (JetLe.sum p.support fun m _ => (hK m).const_mul (p.coeff m)).mono ?_
  calc ∑ m ∈ p.support, |p.coeff m| * K m ≤ ∑ m ∈ p.support, C₁ * η * K m :=
        Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (h2 m) (hK0 m)
    _ ≤ ∑ m ∈ lowMono (B × Fin d) N, C₁ * η * K m :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => mem_lowMono hp hm) fun m _ _ =>
          mul_nonneg (mul_nonneg hC₁ hη) (hK0 m)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-! ### 4. Substitution -/

/-- A substitution by polynomials of degree at most one does not increase the degree. -/
lemma totalDegree_aeval_le {τ : Type} {s : τ → MvPolynomial ι ℝ} (hs : ∀ i, (s i).totalDegree ≤ 1)
    (q : MvPolynomial τ ℝ) : (MvPolynomial.aeval s q).totalDegree ≤ q.totalDegree := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : (algebraMap ℝ (MvPolynomial ι ℝ) (q.coeff m)).totalDegree = 0 := MvPolynomial.totalDegree_C _
  rw [h1, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (MvPolynomial.le_totalDegree hm)
  exact (MvPolynomial.totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (hs i)).trans (by rw [mul_one]))

lemma eval_aeval_sub {τ : Type} (s : τ → MvPolynomial ι ℝ) (q : MvPolynomial τ ℝ) (x : ι → ℝ) :
    MvPolynomial.eval x (MvPolynomial.aeval s q) = MvPolynomial.eval (fun i => MvPolynomial.eval x (s i)) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]

end PCMMassGap
