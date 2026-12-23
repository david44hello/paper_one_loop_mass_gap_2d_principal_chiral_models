-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.BlockOpsDiv
public import PCMMassGap.Proofs.BlockOpsSmooth

/-!
# Block operators, step 3: the map from coarse to fine edges (`[SharpO4, (4.11)]`)

`T₀` spreads the current of a coarse edge along straight lines with the weights of the bump. The remainder `R = b d P - T₀ b' d'` has no divergence,
so `R = c* γ`, and `γ = H d'`. Then `T = T₀ + c* H β'`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Filter

namespace BKer

variable {prof : SmoothL5Profile1D} {K π : ℕ → ℕ → BKer} {b β τ : ℕ → ℕ → Matrix (Fin 2) (Fin 2) BKer} {w : ℕ → ℕ → Fin 2 → BKer}

/-- The sum of the translations by `0, e_k, ..., (L - 1) e_k`. -/
noncomputable def om (L : ℕ) (k : Fin 2) : BKer := ∑ j ∈ Finset.range L, sh ((j : ℤ) • unitAxisStep k)

/-- A difference is a translation times the adjoint difference. -/
lemma oe_dd_eq (l : Fin 2) : dd l = -sh (unitAxisStep l) * star (dd l) := by
  have h2 : sh (unitAxisStep l) * sh (-unitAxisStep l) = 1 := by rw [sh_mul_sh, add_neg_cancel, sh_zero]
  simp only [dd, star_sub, star_sh, star_one]; linear_combination h2

lemma oe_Bd_pow {a C : ℝ} {f : BKer} (h : Bd a C f) (ha : 0 ≤ a) (n : ℕ) : Bd a (C ^ n) (f ^ n) := by
  induction n with
  | zero => simpa [cst_one] using Bd.cst a 1
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h ha

/-- Smooth kernels stay smooth under reflection. -/
lemma oe_Sm_star {L j s : ℕ} {m C : ℝ} {f : BKer} (h : Sm L j s m C f) (hL : L ≠ 0) (hm : 0 ≤ m) (hm1 : m ≤ 1) :
    Sm L j s m (Real.exp 1 ^ j * C) (star f) := fun i k hik => by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hL
  have hC := h.nonneg hL
  have hu : ∀ l, Bd 1 (Real.exp 1) (-sh (unitAxisStep l)) := fun l => by
    have := (Bd.sh 1 (unitAxisStep l)).neg
    rwa [nrm_unit, mul_one] at this
  have h1 : dd 0 ^ i * dd 1 ^ k * star f =
      ((-sh (unitAxisStep 0)) ^ i * (-sh (unitAxisStep 1)) ^ k) * star (dd 0 ^ i * dd 1 ^ k * f) := by
    rw [star_mul, star_mul, star_pow, star_pow]
    conv_lhs => rw [oe_dd_eq 0, oe_dd_eq 1]
    ring
  have h2 := (oe_Bd_pow (hu 0) zero_le_one i).mul (oe_Bd_pow (hu 1) zero_le_one k) zero_le_one
  rw [h1]
  refine ((h i k hik).star.mul_left h2 (by positivity) ((div_le_self hm hL1).trans hm1)).mono le_rfl ?_
  rw [← pow_add, mul_assoc]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ?_ hik) (by positivity)
  exact Real.one_le_exp zero_le_one

/-- A kernel that does not depend on the depth. -/
lemma oe_US_const {j s : ℕ} {m C : ℝ} {G : ℕ → BKer} (hm : 0 < m) (h : ∀ᶠ L in atTop, Sm L j s m C (G L)) :
    US j s fun L _ => G L := by
  refine ⟨m, hm, C, ?_⟩
  filter_upwards [h, eventually_ne_zero] with L h1 hL
  refine ⟨fun _ => h1, fun n n' _ => ?_⟩
  rw [sub_self]
  exact (Sm.zero L j s m).mono le_rfl (mul_nonneg (h1.nonneg hL) (by positivity))

/-- The block weights are smooth on the scale `L` and of size `L ^ (-2)`. -/
theorem bk_us (prof : SmoothL5Profile1D) : US 3 2 fun L _ => star (bk prof L) := by
  obtain ⟨C, hC⟩ := bk_sm prof
  refine oe_US_const one_pos (C := Real.exp 1 ^ 3 * C) ?_
  filter_upwards [eventually_ge_atTop 10] with L hL
  exact oe_Sm_star (hC L hL) (by omega) zero_le_one le_rfl

/-- A fine difference times the sum along the edge is the coarse difference. -/
lemma om_mul_dd {L : ℕ} (hL : L ≠ 0) (k : Fin 2) : om L k * dd k = up L (dd k) := by
  have h : ∀ n : ℕ, (∑ j ∈ Finset.range n, sh ((j : ℤ) • unitAxisStep k)) * dd k = sh ((n : ℤ) • unitAxisStep k) - 1 := fun n => by
    induction n with
    | zero => simp [sh_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih, dd, mul_sub, sh_mul_sh, mul_one,
        show ((n : ℤ) • unitAxisStep k + unitAxisStep k) = ((n + 1 : ℕ) : ℤ) • unitAxisStep k by push_cast; rw [add_smul, one_smul]]
      ring
  rw [om, h L]
  refine sym_ext fun p => ?_
  rw [sym_up hL, dd, sym_sub, sym_sub, sym_one, sym_one, sym_sh, sym_sh]
  congr 3
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  push_cast; ring

lemma oe_om_bd {L : ℕ} (hL : L ≠ 0) (k : Fin 2) {m : ℝ} (hm : 0 ≤ m) : Bd (m / L) (L * Real.exp m) (om L k) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have h1 : ∀ j ∈ Finset.range L, Bd (m / L) (Real.exp m) (sh ((j : ℤ) • unitAxisStep k)) := fun j hj => by
    refine (Bd.sh (m / L) _).mono le_rfl (Real.exp_le_exp.2 ?_)
    have h2 : nrm ((j : ℤ) • unitAxisStep k) = j := by fin_cases k <;> simp [nrm, unitAxisStep]
    have h3 : (j : ℝ) ≤ L := by exact_mod_cast (Finset.mem_range.1 hj).le
    rw [h2, div_mul_eq_mul_div, div_le_iff₀ hL0]
    exact mul_le_mul_of_nonneg_left h3 hm
  have h2 : ∀ S : Finset ℕ, S ⊆ Finset.range L → Bd (m / L) (S.card * Real.exp m) (∑ j ∈ S, sh ((j : ℤ) • unitAxisStep k)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simpa using Bd.zero (m / L)
    | insert a S ha ih =>
      intro hS
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      refine ((h1 a (hS (Finset.mem_insert_self _ _))).add (ih fun x hx => hS (Finset.mem_insert_of_mem hx))).mono le_rfl
        (le_of_eq ?_)
      push_cast; ring
  simpa [om] using h2 _ subset_rfl

/-- The weights of `T₀`. -/
theorem om_us (prof : SmoothL5Profile1D) (k : Fin 2) : US 2 1 fun L _ => star (om L k) * star (bk prof L) := by
  obtain ⟨m, hm, C, h⟩ := (bk_us prof).weaken (j' := 2) (s' := 2) (by norm_num) le_rfl
  refine oe_US_const hm (C := Real.exp m * C) ?_
  filter_upwards [h, eventually_ne_zero] with L h1 hL i k' hik
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  rw [show dd 0 ^ i * dd 1 ^ k' * (star (om L k) * star (bk prof L)) = star (om L k) * (dd 0 ^ i * dd 1 ^ k' * star (bk prof L)) by ring]
  refine ((h1.1 0 i k' hik).mul_left (oe_om_bd hL k hm.le).star (by positivity) le_rfl).mono le_rfl (le_of_eq ?_)
  rw [show 2 + i + k' = (1 + i + k') + 1 by ring, pow_succ]
  field_simp

/-! ### Sums over the coarse lattice -/

lemma oe_sym_zero (f : BKer) : sym f 0 = ((∑' x, f x : ℝ) : ℂ) := by
  rw [sym_eq, Complex.ofReal_tsum]
  exact tsum_congr fun x => by simp [chr]

lemma oe_continuous_sym (f : BKer) : Continuous (sym f) := by
  change Continuous fun p => ∑' x, (f x : ℂ) * chr p x
  exact continuous_tsum (fun x => continuous_const.mul (continuous_chr x)) f.summ fun x p => (norm_term f p x).le

lemma oe_lam_sh {L : ℕ} (hL : L ≠ 0) (g : BKer) (x : LatticeSite) :
    sym (dn L (sh x * g)) 0 = ((∑' y, g (pos L y - x) : ℝ) : ℂ) := by
  rw [oe_sym_zero]; congr 1
  exact tsum_congr fun y => by rw [dn_apply hL, sh_mul_apply]

/-- If all sums of `g` over the coarse lattice have the value `c`, then the sum of `f * g` is `c` times the sum of `f`. -/
lemma oe_lam_const {L : ℕ} (hL : L ≠ 0) {g : BKer} {c : ℝ} (h : ∀ x, ∑' y, g (pos L y - x) = c) (f : BKer) :
    sym (dn L (f * g)) 0 = sym f 0 * c := by
  rw [oe_sym_zero, oe_sym_zero, ← Complex.ofReal_mul]; congr 1
  have hs : Summable fun q : LatticeSite × LatticeSite => f q.1 * g (pos L q.2 - q.1) := by
    have hi : Function.Injective fun q : LatticeSite × LatticeSite => (q.1, pos L q.2) := fun q q' hq => by
      simp only [Prod.mk.injEq] at hq
      exact Prod.ext hq.1 (@pos_injective L ⟨hL⟩ _ _ hq.2)
    refine Summable.of_abs (((summable_pair f g).comp_injective hi).congr fun q => ?_)
    simp [abs_mul]
  calc ∑' y, dn L (f * g) y = ∑' y, ∑' z, f z * g (pos L y - z) := tsum_congr fun y => by rw [dn_apply hL, mul_apply]
    _ = ∑' z, ∑' y, f z * g (pos L y - z) := Summable.tsum_comm (f := fun z y => f z * g (pos L y - z)) hs
    _ = ∑' z, f z * c := tsum_congr fun z => by rw [tsum_mul_left, h]
    _ = _ := tsum_mul_right

lemma oe_sym_dd_zero (k : Fin 2) {p : ℝ × ℝ} (hp : (if k = 0 then p.1 else p.2) = 0) : sym (dd k) p = 0 := by
  rw [sym_dd, hp]; simp

/-- The symbol of the sum along an edge at the aliases of zero. -/
lemma oe_sym_om {L : ℕ} (hL : L ≠ 0) (k : Fin 2) (l : ℕ) {p : ℝ × ℝ} (hp : (if k = 0 then p.1 else p.2) = 2 * Real.pi * l / L) :
    sym (om L k) p = if (L : ℤ) ∣ (l : ℤ) then (L : ℂ) else 0 := by
  rw [om, sym_sum, ← sum_root hL]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sym_sh]
  have h1 : p.1 * (((j : ℤ) • unitAxisStep k).1 : ℤ) + p.2 * (((j : ℤ) • unitAxisStep k).2 : ℤ) = 2 * Real.pi * j / L * (l : ℤ) := by
    have h2 : p.1 * (((j : ℤ) • unitAxisStep k).1 : ℤ) + p.2 * (((j : ℤ) • unitAxisStep k).2 : ℤ) = (if k = 0 then p.1 else p.2) * j := by
      fin_cases k <;> simp [unitAxisStep]
    rw [h2, hp]; push_cast; ring
  rw [h1]

/-- The sum of a kernel over the lattice is `L ^ 2` times its sum over a coset, if all cosets give the same. -/
lemma oe_total {L : ℕ} (hL : L ≠ 0) {g : BKer} {c : ℝ} (h : ∀ x, ∑' y, g (pos L y - x) = c) (h0 : sym g 0 = 0) : c = 0 := by
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL
  have h1 := oe_lam_const hL h (om L 0 * om L 1)
  have h2 : sym (om L 0 * om L 1) 0 = (L : ℂ) * L := by
    rw [sym_mul, oe_sym_om hL 0 0 (by simp), oe_sym_om hL 1 0 (by simp)]; simp
  rw [h2, sym_dn hL, Finset.sum_eq_zero, mul_zero] at h1
  · have h3 := h1.symm
    simpa [hL0] using h3
  · rintro ⟨l1, l2⟩ hl
    simp only [Finset.mem_product, Finset.mem_range] at hl
    rw [sym_mul, sym_mul, oe_sym_om hL 0 l1 (by simp), oe_sym_om hL 1 l2 (by simp)]
    have hd : ∀ l : ℕ, l < L → (L : ℤ) ∣ (l : ℤ) → l = 0 := fun l h1 h2 => Nat.eq_zero_of_dvd_of_lt (by exact_mod_cast h2) h1
    by_cases h3 : (L : ℤ) ∣ (l1 : ℤ)
    · by_cases h4 : (L : ℤ) ∣ (l2 : ℤ)
      · rw [hd l1 hl.1 h3, hd l2 hl.2 h4]
        have h5 : (((0 : ℝ × ℝ).1 + 2 * Real.pi * ((0 : ℕ) : ℝ)) / L, ((0 : ℝ × ℝ).2 + 2 * Real.pi * ((0 : ℕ) : ℝ)) / L) = (0 : ℝ × ℝ) := by
          ext <;> simp
        rw [h5, h0, mul_zero]
      · simp [h4]
    · simp [h3]

/-- The sums of the stream function over the coarse lattice vanish. -/
lemma oe_coset_zero {L : ℕ} (hL : L ≠ 0) {P w0 w1 T0 T1 F0 F1 g : BKer} (hP : ∀ x, ∑' y, P (pos L y - x) = 1)
    (h0 : P * (w0 * dd 0) - T0 * up L (F0 * dd 0) = -(star (dd 1) * g))
    (h1 : P * (w1 * dd 1) - T1 * up L (F1 * dd 1) = star (dd 0) * g) (x : LatticeSite) : ∑' y, g (pos L y - x) = 0 := by
  have hz : ∀ k, sym (dd k) 0 = 0 := fun k => oe_sym_dd_zero k (by simp)
  -- the sums of the remainder vanish
  have hR : ∀ (k : Fin 2) (w T F : BKer) (v : LatticeSite), sym (dn L (sh v * (P * (w * dd k) - T * up L (F * dd k)))) 0 = 0 := by
    intro k w T F v
    rw [show sh v * (P * (w * dd k) - T * up L (F * dd k)) = (sh v * w * dd k) * P - up L (F * dd k) * (sh v * T) by ring,
      map_sub, sym_sub, dn_up_mul, oe_lam_const hL hP]
    simp only [sym_mul, hz, mul_zero, zero_mul, sub_zero]
  have hS : ∀ (k : Fin 2) (v : LatticeSite), sym (dn L (sh v * (star (dd k) * g))) 0 = 0 →
      ∑' y, g (pos L y - (v - unitAxisStep k)) = ∑' y, g (pos L y - v) := by
    intro k v h2
    rw [show sh v * (star (dd k) * g) = sh (v - unitAxisStep k) * g - sh v * g by
      rw [sub_eq_add_neg v, ← sh_mul_sh]; simp only [dd, star_sub, star_sh, star_one]; ring, map_sub, sym_sub, oe_lam_sh hL, oe_lam_sh hL,
      sub_eq_zero] at h2
    exact_mod_cast h2
  have hS0 : ∀ v : LatticeSite, ∑' y, g (pos L y - (v - unitAxisStep 0)) = ∑' y, g (pos L y - v) := fun v =>
    hS 0 v (by rw [← h1]; exact hR 1 _ _ _ v)
  have hS1 : ∀ v : LatticeSite, ∑' y, g (pos L y - (v - unitAxisStep 1)) = ∑' y, g (pos L y - v) := fun v =>
    hS 1 v (by
      rw [show star (dd 1) * g = -(P * (w0 * dd 0) - T0 * up L (F0 * dd 0)) by rw [h0, neg_neg], mul_neg, map_neg, sym_neg, hR 0, neg_zero])
  -- so they do not depend on the coset
  set S : LatticeSite → ℝ := fun v => ∑' y, g (pos L y - v) with hSdef
  have e1 : ∀ (n m : ℤ), S (n, m) = S (0, m) := fun n m => by
    have hstep : ∀ n : ℤ, S (n - 1, m) = S (n, m) := fun n => by
      have := hS0 (n, m); simpa [unitAxisStep] using this
    induction n using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [← hstep, add_sub_cancel_right, ih]
    | pred n ih => rw [hstep, ih]
  have e2 : ∀ m : ℤ, S (0, m) = S (0, 0) := fun m => by
    have hstep : ∀ m : ℤ, S (0, m - 1) = S (0, m) := fun m => by
      have := hS1 (0, m); simpa [unitAxisStep] using this
    induction m using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [← hstep, add_sub_cancel_right, ih]
    | pred n ih => rw [hstep, ih]
  have e3 : ∀ v, S v = S (0, 0) := fun v => (e1 v.1 v.2).trans (e2 v.2)
  -- and the total sum vanishes, because the symbol vanishes on an axis
  have hax : ∀ t ∈ Set.Ioo (0 : ℝ) 1, sym g (t, 0) = 0 := fun t ht => by
    have h2 := congrArg (fun f => sym f (t, 0)) h1
    simp only [sym_mul, sym_sub, sym_up hL, sym_star] at h2
    rw [oe_sym_dd_zero 1 (p := (t, 0)) (by simp), oe_sym_dd_zero 1 (p := ((L : ℝ) * t, (L : ℝ) * 0)) (by simp)] at h2
    have h3 : sym (dd 0) (t, 0) ≠ 0 := fun h4 => by
      rw [sym_dd] at h4
      have h5 := congrArg Complex.im h4
      simp only [ite_true, Complex.sub_im, Complex.one_im, sub_zero, Complex.zero_im] at h5
      rw [mul_comm, Complex.exp_ofReal_mul_I_im] at h5
      exact (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_gt_three])).ne' h5
    have h4 : (starRingEnd ℂ) (sym (dd 0) (t, 0)) * sym g (t, 0) = 0 := by rw [← h2]; ring
    exact (mul_eq_zero.1 h4).resolve_left (by simpa using h3)
  have h00 : sym g 0 = 0 := by
    have hc : Continuous fun t : ℝ => sym g (t, 0) := (oe_continuous_sym g).comp (by fun_prop)
    have h2 : Tendsto (fun t : ℝ => sym g (t, 0)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (sym g (0, 0))) :=
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun t : ℝ => sym g (t, 0)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
      exact (hax t ht).symm
    exact tendsto_nhds_unique h2 h3
  exact (e3 x).trans (oe_total hL e3 h00)

/-- **The intertwiner.** -/
theorem exists_inter (hK : PrecData prof K π) (hb : LiftData K b β w) : ∃ τ, InterData prof π b τ := by
  have hT := fun k => om_us prof k
  have hR : ∀ i, US 2 1 fun L h => π L h * (w L h i * dd i) - star (om L i) * star (bk prof L) * up L (w L (h + 1) i * dd i) := fun i => by
    refine US.sub ?_ ((hT i).mul_up ((hb.w_ub i).succ.mul (UB.dd i)))
    refine ((hK.pi_us.dd_mul i).mul_left (hb.w_ub i)).congr (Eventually.of_forall fun L h => ?_)
    ring
  have hdiv : ∀ᶠ L in atTop, ∀ h, ∑ i, star (dd i) * (w L h i * dd i) = K L h := by
    filter_upwards [hb.div, hb.b_d] with L h1 h2 h
    have h3 := congrFun (congrFun (h1 h) 0) 0
    rw [Matrix.mul_apply] at h3
    simp only [h2] at h3
    simpa [Dm] using h3
  obtain ⟨γ, hγ, hγR⟩ := exists_fine_curl (hR 0) (hR 1) (by
    filter_upwards [hdiv, hK.K_pi, eventually_ne_zero] with L h1 h2 hL h
    have h3 := h1 h
    have h4 := congrArg (up L) (h1 (h + 1))
    have h5 := h2 h
    have h6 : ∀ i, star (dd i) * star (om L i) = up L (star (dd i)) := fun i => by
      rw [← star_mul, om_mul_dd hL, star_up]
    rw [Fin.sum_univ_two] at h3 h4
    simp only [map_add, map_mul] at h4 ⊢
    linear_combination π L h * h3 - star (bk prof L) * h4 + h5 - star (bk prof L) * (up L (w L (h + 1) 0) * up L (dd 0)) * h6 0 -
      star (bk prof L) * (up L (w L (h + 1) 1) * up L (dd 1)) * h6 1)
  obtain ⟨H0, H1, hH0, hH1, hH⟩ := exists_coarse_division hγ (by
    filter_upwards [hγR, hK.pi_one, eventually_ne_zero] with L h1 h2 hL h x
    exact oe_coset_zero hL (h2 h) (h1 h).1 (h1 h).2 x)
  refine ⟨fun L h => Matrix.of fun i j => (if i = j then star (om L i) * star (bk prof L) else 0) +
    star (Cm 0 i) * (H0 L h * up L (β L (h + 1) 0 j) + H1 L h * up L (β L (h + 1) 1 j)), ?_, ?_, ?_⟩
  · intro i j
    refine US.add ?_ ?_
    · by_cases hij : i = j
      · simpa only [hij, ite_true] using hT j
      · simpa only [hij, ite_false] using US.zero 2 1
    · have h1 := (hH0.mul_up (hb.β_ub 0 j).succ).add (hH1.mul_up (hb.β_ub 1 j).succ)
      by_cases hi : i = 0
      · subst hi
        refine (h1.star_dd_mul 1).neg.congr (Eventually.of_forall fun L h => ?_)
        simp [Cm]
      · obtain rfl : i = 1 := by omega
        refine (h1.star_dd_mul 0).congr (Eventually.of_forall fun L h => ?_)
        simp [Cm]
  · filter_upwards [eventually_ne_zero] with L hL h
    have h6 : ∀ i, star (dd i) * star (om L i) = up L (star (dd i)) := fun i => by
      rw [← star_mul, om_mul_dd hL, star_up]
    ext1 i j
    obtain rfl : i = 0 := Subsingleton.elim _ _
    fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Dm, Cm]
      linear_combination star (bk prof L) * h6 0
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Dm, Cm]
      linear_combination star (bk prof L) * h6 1
  · filter_upwards [hγR, hH, hb.b_d, hb.β_mul] with L h1 h2 h3 h4 h
    have h5 : ∀ k, β L (h + 1) k 0 * (w L (h + 1) 0 * dd 0) + β L (h + 1) k 1 * (w L (h + 1) 1 * dd 1) = dd k := fun k => by
      have h6 : β L (h + 1) * (b L (h + 1) * Dm) = Dm := by rw [← Matrix.mul_assoc, h4, Matrix.one_mul]
      have h7 := congrFun (congrFun h6 k) 0
      rw [Matrix.mul_apply, Fin.sum_univ_two, h3, h3] at h7
      simpa [Dm] using h7
    have h60 := congrArg (up L) (h5 0)
    have h61 := congrArg (up L) (h5 1)
    obtain ⟨h7, h8⟩ := h1 h
    simp only [map_add, map_mul] at h60 h61 h7 h8
    have h9 := h2 h
    ext1 i j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Matrix.map_apply, h3, h3, Matrix.smul_apply, h3, smul_eq_mul, map_mul, map_mul]
    fin_cases i
    · simp only [Matrix.of_apply, Cm, Fin.zero_eta, Fin.isValue, ite_true, zero_ne_one, ite_false, star_neg]
      linear_combination -star (dd 1) * H0 L h * h60 - star (dd 1) * H1 L h * h61 + star (dd 1) * h9 - h7
    · simp only [Matrix.of_apply, Cm, Fin.mk_one, Fin.isValue, ite_true, one_ne_zero, ite_false]
      linear_combination star (dd 0) * H0 L h * h60 + star (dd 0) * H1 L h * h61 - star (dd 0) * h9 - h8

end BKer

end PCMMassGap
