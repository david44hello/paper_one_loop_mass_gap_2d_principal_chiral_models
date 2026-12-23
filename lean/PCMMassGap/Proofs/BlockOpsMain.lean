-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.SharpO4Operators
public import PCMMassGap.Proofs.BlockOpsPrec
public import PCMMassGap.Proofs.BlockOpsLift
public import PCMMassGap.Proofs.BlockOpsDress
public import PCMMassGap.Proofs.BlockOpsInter
public import PCMMassGap.Proofs.BlockOpsDefect
public import PCMMassGap.Proofs.BlockOpsCov

/-!
# Block operators, part 9: `[SharpO4, Lemmas 4.1 and 4.2]`

The order of the choices: the precisions, the edge operator `b`, the map `T`, the two factors `z, η` of the defect, the constant `λ`, the dressed
edge operator with its root and with `c₀`. All constants are fixed at this point. Then the block size is taken large, and the covariance is
constructed for each block size.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Filter

namespace BKer

/-- Common constants for a finite number of families. -/
lemma UB.common {ι : Type*} [Finite ι] {F : ι → ℕ → ℕ → BKer} (h : ∀ i, UB (F i)) :
    ∃ a > 0, ∃ C, ∀ a' ≤ a, ∀ C' ≥ C, ∀ᶠ L : ℕ in atTop, ∀ i, HBd (1 / (L : ℝ)) a' C' (F i L) := by
  choose a ha C hC using h
  obtain ⟨a0, ha0, hle⟩ : ∃ a0 > 0, ∀ i, a0 ≤ a i := by
    cases isEmpty_or_nonempty ι
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min a
      exact ⟨a i, ha i, hi⟩
  obtain ⟨C0, hC0⟩ : ∃ C0, ∀ i, C i ≤ C0 := by
    obtain ⟨M, hM⟩ := (Set.finite_range C).bddAbove
    exact ⟨M, fun i => hM ⟨i, rfl⟩⟩
  refine ⟨a0, ha0, C0, fun a' h1 C' h2 => ?_⟩
  refine (eventually_all.2 hC).mono fun L hL i => ?_
  exact (hL i).mono (h1.trans (hle i)) ((hC0 i).trans h2) (inv_nat_mem L).1

/-- The same for the operators from the coarse to the fine lattice. -/
lemma US.common {ι : Type*} [Finite ι] {j s : ℕ} {G : ι → ℕ → ℕ → BKer} (h : ∀ i, US j s (G i)) :
    ∃ a > 0, ∃ C, ∀ a' ≤ a, ∀ C' ≥ C, ∀ᶠ L : ℕ in atTop, ∀ i, HSm L j s a' C' (G i L) := by
  choose a ha C hC using h
  obtain ⟨a0, ha0, hle⟩ : ∃ a0 > 0, ∀ i, a0 ≤ a i := by
    cases isEmpty_or_nonempty ι
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min a
      exact ⟨a i, ha i, hi⟩
  obtain ⟨C0, hC0⟩ : ∃ C0, ∀ i, C i ≤ C0 := by
    obtain ⟨M, hM⟩ := (Set.finite_range C).bddAbove
    exact ⟨M, fun i => hM ⟨i, rfl⟩⟩
  refine ⟨a0, ha0, C0, fun a' h1 C' h2 => ?_⟩
  refine (eventually_all.2 hC).mono fun L hL i => ?_
  exact (hL i).mono (h1.trans (hle i)) ((hC0 i).trans h2)

lemma Am_ub (c0 : ℝ) {ell : ℕ → ℕ → Matrix (Fin 2) (Fin 2) BKer} (h : ∀ i j, UB fun L h => ell L h i j) (i : Fin 4) (j : Fin 2) :
    UB fun L h => Am c0 (ell L h) i j := by
  fin_cases i <;> fin_cases j
  exacts [UB.cst _, UB.zero, UB.zero, UB.cst _, h 0 0, h 0 1, h 1 0, h 1 1]

lemma matMul_ub {l m n : ℕ} {M : ℕ → ℕ → Matrix (Fin l) (Fin m) BKer} {N : ℕ → ℕ → Matrix (Fin m) (Fin n) BKer}
    (hM : ∀ i j, UB fun L h => M L h i j) (hN : ∀ i j, UB fun L h => N L h i j) (i : Fin l) (j : Fin n) :
    UB fun L h => (M L h * N L h) i j := by
  simp only [Matrix.mul_apply]
  exact UB.sum _ fun k => (hM i k).mul (hN k j)

lemma Dm_ub (i : Fin 2) (j : Fin 1) : UB fun _ _ => Dm i j := UB.dd i

lemma Cm_ub (i : Fin 1) (j : Fin 2) : UB fun _ _ => Cm i j := by
  simp only [Cm, Matrix.of_apply]
  split_ifs
  · exact (UB.dd 1).neg
  · exact UB.dd 0

lemma lamAt_ub (lam : ℝ) : UB fun _ h => lamAt lam h := by
  refine ((UB.cst lam).zeroCase ⟨1, one_pos, _, Bd.zero 1⟩).congr (Eventually.of_forall fun L h => ?_)
  unfold lamAt; split_ifs <;> simp [cst_zero]

lemma drs_ub (lam : ℝ) {β : ℕ → ℕ → Matrix (Fin 2) (Fin 2) BKer} (h : ∀ i j, UB fun L h => β L h i j) (i j : Fin 2) :
    UB fun L h => drs lam β L h i j := by
  have h1 : ∀ i j, UB fun _ _ => (Cmᴴ : Matrix (Fin 2) (Fin 1) BKer) i j := fun i j => (Cm_ub j i).star
  have h2 := matMul_ub (matMul_ub h h1) (matMul_ub Cm_ub h) i j
  simpa only [drs, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using (h i j).add ((lamAt_ub lam).mul h2)

/-- **The scalar block operators of `[SharpO4, Lemmas 4.1 and 4.2]`.** -/
theorem exists_ringFam (prof : SmoothL5Profile1D) : ∃ m C c0 : ℝ, 0 < m ∧ 0 ≤ C ∧ 0 < c0 ∧ c0 ≤ 1 ∧ ∀ᶠ L : ℕ in atTop,
    ∃ K π ell n ν, RingFam prof L m C c0 K π ell n ν ∧ ∃ mC Cc Ck, CovData prof L K mC Cc Ck := by
  obtain ⟨K, π, hK⟩ := exists_precision prof
  obtain ⟨b, β, w, hb⟩ := exists_lift hK
  obtain ⟨τ, hτ⟩ := exists_inter hK hb
  obtain ⟨z, η, hd⟩ := exists_defect hK hb hτ
  obtain ⟨lam, hlam, s, hs, hs2⟩ := exists_lam hd
  obtain ⟨c0, bt, ell, ht⟩ := exists_dress hK hb hlam
  let A : ℕ → ℕ → Matrix (Fin 4) (Fin 2) BKer := fun L h => Am c0 (ell L h)
  let n : ℕ → ℕ → Matrix (Fin 4) (Fin 4) BKer := fun L h => nM L (A L h) (drs lam β L h) (τ L h) (A L (h + 1))
  let ν : ℕ → ℕ → Matrix (Fin 5) (Fin 4) BKer := fun L h => νM (s L h) (β L (h + 1)) (drs lam β L (h + 1)) (A L (h + 1))
  have hA : ∀ i j, UB fun L h => A L h i j := Am_ub c0 ht.ell_ub
  have hAs : ∀ i j, UB fun L h => (A L h)ᴴ i j := fun i j => (hA j i).star
  have hAs' : ∀ i j, UB fun L h => (A L (h + 1))ᴴ i j := fun i j => (hAs i j).succ
  have hβt := drs_ub lam hb.β_ub
  have hX : ∀ e, UB fun L h => Xk c0 (ell L h) e 0 := fun e => matMul_ub hA Dm_ub e 0
  -- the fine part of `M`
  have hn : ∀ i j, US 2 1 fun L h => n L h i j := fun i j => by
    have h1 : ∀ k, UB fun L h => (A L h * drs lam β L h) i k := matMul_ub hA hβt i
    have h2 : US 2 1 fun L h => ∑ k, ∑ l, (A L h * drs lam β L h) i k * (τ L h k l * up L ((A L (h + 1))ᴴ l j)) :=
      US.sum _ fun k => US.sum _ fun l => ((hτ.τ_us k l).mul_up (hAs' l j)).mul_left (h1 k)
    refine h2.congr (Eventually.of_forall fun L h => ?_)
    simp only [n, nM]
    rw [← Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum]; congr 1
  -- the operator `N`
  have hν : ∀ i j, UB fun L h => ν L h i j := fun i j => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [ν, νM_last, ν2, Matrix.smul_apply, smul_eq_mul]
      exact hs.mul (matMul_ub Cm_ub (matMul_ub (fun i j => (hb.β_ub i j).succ) hAs') 0 j)
    · simp only [ν, νM_castSucc, ν1, Matrix.sub_apply]
      refine UB.sub ?_ (matMul_ub (fun i j => (hA i j).succ) (matMul_ub (fun i j => (hβt i j).succ) hAs') i j)
      by_cases hij : i = j
      · subst hij; simpa using UB.one
      · simpa [Matrix.one_apply_ne hij] using UB.zero
  obtain ⟨a1, h1, C1, H1⟩ := UB.common (fun _ : Unit => hK.K_ub)
  obtain ⟨a2, h2, C2, H2⟩ := UB.common hX
  obtain ⟨a3, h3, C3, H3⟩ := UB.common (fun q : Fin 2 × Fin 2 => ht.ell_ub q.1 q.2)
  obtain ⟨a4, h4, C4, H4⟩ := UB.common (fun q : Fin 5 × Fin 4 => hν q.1 q.2)
  obtain ⟨a5, h5, C5, H5⟩ := US.common (fun _ : Unit => hK.pi_us.weaken (j' := 2) (s' := 0) (by norm_num) le_rfl)
  obtain ⟨a6, h6, C6, H6⟩ := US.common (fun q : Fin 4 × Fin 4 => hn q.1 q.2)
  obtain ⟨m, hm, m1, m2, m3, m4, m5, m6⟩ : ∃ m > 0, m ≤ a1 ∧ m ≤ a2 ∧ m ≤ a3 ∧ m ≤ a4 ∧ m ≤ a5 ∧ m ≤ a6 :=
    ⟨min a1 (min a2 (min a3 (min a4 (min a5 a6)))), by positivity, by simp, by simp, by simp, by simp, by simp, by simp⟩
  obtain ⟨C, hC, k1, k2, k3, k4, k5, k6⟩ : ∃ C ≥ 0, C1 ≤ C ∧ C2 ≤ C ∧ C3 ≤ C ∧ C4 ≤ C ∧ C5 ≤ C ∧ C6 ≤ C :=
    ⟨max 0 (max C1 (max C2 (max C3 (max C4 (max C5 C6))))), by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  refine ⟨m, C, c0, hm, hC, ht.hc0, ht.hc1.le, ?_⟩
  filter_upwards [H1 m m1 C k1, H2 m m2 C k2, H3 m m3 C k3, H4 m m4 C k4, H5 m m5 C k5, H6 m m6 C k6, exists_cov hK, eventually_ne_zero,
    hK.K_star, hK.K_pi, hK.Q_pi, hK.pi_one, hK.pi_aff1, hK.pi_aff2, hb.β_herm, hb.b_mul, hb.β_mul, hb.div, hτ.d_τ,
    hτ.τ_d.and (hs2.and (ht.bt_mul.and (ht.mul_bt.and (ht.ell_sq.and (hd.curl.and hd.defect)))))]
    with L e1 e2 e3 e4 e5 e6 hcov hL kstar kpi qpi pone paff1 paff2 bherm bmul mulb div dτ ⟨τd, hss, btm, mbt, lsq, curl, defect⟩
  have hAA : ∀ h, (A L h)ᴴ * A L h = bt L h := fun h => by
    simp only [A]; rw [Am_star_mul ht.hc0.le, lsq, add_sub_cancel]
  have hdd : ∀ h, bt L h * Dm = b L h * Dm := fun h => dressed_d (mulb h) (btm h) (lam := if h = 0 then 0 else lam) rfl
  have hherm : ∀ h, (drs lam β L h)ᴴ = drs lam β L h := fun h => by
    simp only [drs, lamAt]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, bherm, star_cst, Matrix.mul_assoc]
  refine ⟨K L, π L, ell L, n L, ν L, ?_, hcov⟩
  exact {
    hL := hL
    hm := hm
    hc0 := ht.hc0
    hc1 := ht.hc1.le
    K_zero := hK.K_zero L
    K_star := kstar
    K_pi := kpi
    Q_pi := qpi
    XX := fun h => X_star_X (hAA h) (hdd h) (div h)
    e47 := fun h => M_star_M (hAA h) (hAA (h + 1)) (mbt h) (mbt (h + 1)) (bherm h) (bherm (h + 1))
      (lam := if h = 0 then 0 else lam) (lam' := lam) rfl (by simp [drs, lamAt]) (curl h) (defect h) (hss h).1 (hss h).2
    e48 := fun h => M_star_X (hAA h) (mbt h) (hherm h) (dτ h)
    e49 := fun h => M_X' (hAA (h + 1)) (hdd h) (hdd (h + 1)) (mbt h) (τd h)
    e410 := fun h => N_X' (hAA (h + 1)) (hdd (h + 1)) (mbt (h + 1)) (mulb (h + 1))
    pi_one := pone
    pi_aff1 := paff1
    pi_aff2 := paff2
    ell_zero := ht.ell_zero L
    K_bd := e1 ()
    X_bd := e2
    ell_bd := fun i j => e3 (i, j)
    ν_bd := fun i j => e4 (i, j)
    pi_sm := e5 ()
    n_sm := fun i j => e6 (i, j) }

end BKer

/-- **`[SharpO4, Lemmas 4.1 and 4.2]`: the scalar block operators exist.** -/
theorem sharpO4ScalarOperators : SharpO4ScalarOperators where
  sharpO4_scalar_operators prof := by
    obtain ⟨m, C, c0, hm, hC, hc0, hc1, h⟩ := BKer.exists_ringFam prof
    obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 h
    have hr := zero_le_one.trans (BKer.one_le_rowC hm)
    refine ⟨max L₀ 16, le_max_right _ _, m / 2, C * BKer.rowC m, C * BKer.rowC m, C * BKer.rowC m, 5 * (C * BKer.rowC m),
      5 * (C * BKer.rowC m), by positivity, by positivity, by positivity, by positivity, by positivity, by positivity, c0, hc0, hc1,
      fun L hL _ => ?_⟩
    obtain ⟨K, π, ell, n, ν, R, mC, Cc, Ck, hCk⟩ := hL₀ L ((le_max_left _ _).trans hL)
    exact ⟨R.toFamily hCk, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end PCMMassGap
