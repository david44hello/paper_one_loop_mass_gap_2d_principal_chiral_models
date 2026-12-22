-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeDefs30B
import Mathlib

/-!
# Section 3: the class on the easy cases

Checks of the definitions of `SectionThreeDefs30B`: the cover without bad bonds, the class without
errors, the identity configuration, the small ball, and the energy at depth zero.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

/-! ### The cover -/

/-- Without bad bonds the cover sum is `1`. -/
lemma mandatorySum_empty {Site Bond : Type*} [Fintype Site] [DecidableEq Site]
    [Fintype Bond] [DecidableEq Bond] (k : Finset Site → Finset Bond → ℝ) :
    mandatorySum k (∅ : Finset Bond) = 1 := by
  unfold mandatorySum
  rw [Finset.sum_eq_single (∅ : Finset (Finset Site × Finset Bond))]
  · simp
  · intro Γ hΓ hne
    exfalso
    obtain ⟨-, h1, -, -, h4⟩ := Finset.mem_filter.mp hΓ
    obtain ⟨γ, hγ⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨b, hb⟩ := (h1 γ hγ).2
    have hmem : b ∈ Γ.biUnion Prod.snd := Finset.mem_biUnion.mpr ⟨γ, hγ, hb⟩
    rw [h4] at hmem
    simp at hmem
  · intro h
    exact (h (by simp)).elim

/-- Without labels a configuration with a bad bond has cover `0`. -/
lemma mandatorySum_zero_of_nonempty {Site Bond : Type*} [Fintype Site] [DecidableEq Site]
    [Fintype Bond] [DecidableEq Bond] {Bad : Finset Bond} (h : Bad.Nonempty) :
    mandatorySum (fun (_ : Finset Site) (_ : Finset Bond) => (0 : ℝ)) Bad = 0 := by
  unfold mandatorySum
  refine Finset.sum_eq_zero fun Γ hΓ => ?_
  obtain ⟨-, -, -, -, h4⟩ := Finset.mem_filter.mp hΓ
  have hne : Γ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    rw [← h4] at h
    simp at h
  obtain ⟨γ, hγ⟩ := hne
  exact Finset.prod_eq_zero hγ rfl

/-- The cover part of the state without labels is `0` or `1`. -/
lemma ClassState.zero_coverPart {M : PCMGroupRep} (P H : ℝ) (n : ℕ) [NeZero n]
    (V : TorusConfig M n) :
    (ClassState.zero M).coverPart P H n V =
      if badBonds M n (terminalCutoff P H) V = ∅ then 1 else 0 := by
  have hw : (ClassState.zero M).cov.torusWeight (levelRad H) n V = fun _ _ => 0 := by
    funext S D
    simp [ClassState.zero, CovFamily.zero, CovFamily.torusWeight]
  unfold ClassState.coverPart
  rw [hw]
  split_ifs with h
  · rw [h, mandatorySum_empty]
  · exact mandatorySum_zero_of_nonempty (Finset.nonempty_iff_ne_empty.mpr h)

/-! ### The state without errors is in the class -/

lemma ErrFamily.zero_reg {M : PCMGroupRep}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (L : ℕ) (Cadm P H A cap : ℝ)
    (hcap : 0 ≤ cap) : (ErrFamily.zero M).Reg T L Cadm P H A cap where
  bulk_shape X s h := (h rfl).elim
  bulk_local X s q q' _ := rfl
  bulk_meas X s := measurable_const
  bulk_spin X s u v q := rfl
  bulk_square X s g q := rfl
  bulk_bound := ⟨fun _ => 0, fun _ => le_rfl, fun X s r v hv q hq => by
      refine ⟨contDiffAt_const, fun _ => ?_⟩
      have h0 : (fun θ : Fin r → ℝ => (ErrFamily.zero M).bulk X s (moveCfg M T v θ q)) =
          fun _ => (0 : ℝ) := rfl
      rw [h0]
      rcases Nat.eq_zero_or_pos r with rfl | hr0
      · simp
      · rw [iteratedFDeriv_const_of_ne (Nat.pos_iff_ne_zero.mp hr0)]; simp,
    fun S => by simpa using hcap⟩
  wind_shape n _ _ o X s h := (h rfl).elim
  wind_local n _ _ o X s q q' _ := rfl
  wind_meas n _ _ o X s := measurable_const
  wind_bound n _ _ o := ⟨fun _ => 0, fun _ => le_rfl, fun X s r v hv q hq => by
      refine ⟨contDiffAt_const, fun _ => ?_⟩
      have h0 : (fun θ : Fin r → ℝ => (ErrFamily.zero M).wind n o X s (moveCfg M T v θ q)) =
          fun _ => (0 : ℝ) := rfl
      rw [h0]
      rcases Nat.eq_zero_or_pos r with rfl | hr0
      · simp
      · rw [iteratedFDeriv_const_of_ne (Nat.pos_iff_ne_zero.mp hr0)]; simp,
    fun S => by simpa using hcap⟩

lemma CovFamily.zero_reg {M : PCMGroupRep} (L : ℕ) (Cadm H A cap : ℝ) (hcap : 0 ≤ cap) :
    (CovFamily.zero M).Reg L Cadm H A cap where
  bulk_shape S D s h := (h rfl).elim
  bulk_local S D s q q' _ := rfl
  bulk_meas S D s := measurable_const
  bulk_spin S D s u v q := rfl
  bulk_square S D s g q := rfl
  bulk_bound := ⟨fun _ => 0, fun _ => le_rfl, fun S D s q => by simp [CovFamily.zero],
    fun Λ => by simpa using hcap⟩
  wind_shape n _ _ S D s h := (h rfl).elim
  wind_local n _ _ S D s q q' _ := rfl
  wind_meas n _ _ S D s := measurable_const
  wind_bound n _ _ := ⟨fun _ => 0, fun _ => le_rfl, fun S D s q => by simp [CovFamily.zero],
    fun x Λ => by simpa using hcap⟩

/-- The state without errors and labels is in the class at every level. -/
lemma ClassState.zero_inClass {M : PCMGroupRep}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (L : ℕ) (Cadm P : ℝ) {H : ℝ}
    (hH : 0 ≤ H) : InClass T L Cadm P H (ClassState.zero M) where
  theta_le := by
    change |(0 : ℝ)| ≤ _
    rw [abs_zero]
    exact Real.rpow_nonneg hH _
  err_reg := ErrFamily.zero_reg T L Cadm P H _ _ (Real.rpow_nonneg hH _)
  err_square X s h := (h rfl).elim
  err_normalized X s := ⟨rfl, fun A₁ A₂ => by
    have h0 : (fun θ : ℝ => (ClassState.zero M).err.bulk X s
        (fun x => expG M T (fun a => θ * ((x.1 : ℝ) * A₁ a + (x.2 : ℝ) * A₂ a)))) =
        fun _ => (0 : ℝ) := rfl
    rw [h0]
    simp⟩
  cov_reg := CovFamily.zero_reg L Cadm H _ _ (Real.exp_pos _).le

/-! ### The identity configuration -/

lemma chordDist_self' (M : PCMGroupRep) (g : M.G) : M.chordDist g g = 0 := by
  simp [PCMGroupRep.chordDist, frobNormSq, frobInner]

lemma rho_mul_conjTranspose (M : PCMGroupRep) (g : M.G) : M.ρ g * (M.ρ g)ᴴ = 1 :=
  mul_eq_one_comm.mp (M.ρ_unitary g)

lemma relCoord_const (M : PCMGroupRep) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (g : M.G) (x : LatticeSite) (a : Fin M.dim) : relCoord M T (fun _ => g) x a = 0 := by
  simp [relCoord, rho_mul_conjTranspose, frobInner]

/-- The chart vanishes at its anchor. -/
lemma relCoord_anchor (M : PCMGroupRep) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (q : LatticeSite → M.G) (a : Fin M.dim) : relCoord M T q (0, 0) a = 0 := by
  simp [relCoord, rho_mul_conjTranspose, frobInner]

lemma compS_const (M : PCMGroupRep) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (g : M.G) : compS M T (fun _ => g) = 0 := by
  simp [compS, relCoord_const]

/-- The seven lists vanish at a constant configuration. -/
lemma listsAt_const {M : PCMGroupRep} (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {σ : ℝ} (P : CanonLists M σ) (b : ℝ) (mask : ℝ → Prop) (g : M.G) :
    listsAt T P b mask (fun _ => g) = 0 := by
  have hc : ∀ {n : ℕ} (hn : n ≠ 0) (c : ColorList M n σ), evalColor T c mask (fun _ => g) = 0 := by
    intro n hn c
    have : NeZero n := ⟨hn⟩
    unfold evalColor
    simp [relCoord_const, Finset.prod_const, hn]
  have hq : ∀ c : FullQuadCoeffSpace σ, evalQuad T c mask (fun _ => g) = 0 := by
    intro c
    unfold evalQuad quadPacket
    simp [relCoord_const, compS_const]
  unfold listsAt
  rw [hc (by norm_num), hc (by norm_num), hc (by norm_num), hc (by norm_num), hc (by norm_num),
    hq, hq]
  simp

/-- The seven zero lists have value zero. -/
lemma listsAt_zero {M : PCMGroupRep} (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (σ b : ℝ) (mask : ℝ → Prop) (q : LatticeSite → M.G) :
    listsAt T (CanonLists.zero M σ) b mask q = 0 := by
  simp [listsAt, CanonLists.zero, evalColor, evalQuad, weightedL1Zero]

/-! ### The energy at depth zero, at the identity, and from below -/

/-- Folding a unit mass at `p` to the torus gives the unit mass at the image of `p`. -/
lemma tsum_fold_single (n : ℕ) [NeZero n] (p : LatticeSite) (y : TorusSite n) :
    ∑' k : LatticeSite, (if latAdd (liftSite y) (latScale (n : ℤ) k) = p then (1 : ℝ) else 0) =
      if y = projTorus n p then 1 else 0 := by
  set yk := (torusLatticeEquiv n).symm p with hyk
  have hp : torusLatticeEquiv n yk = p := (torusLatticeEquiv n).apply_symm_apply p
  have hiff : ∀ k : LatticeSite, latAdd (liftSite y) (latScale (n : ℤ) k) = p ↔ y = yk.1 ∧ k = yk.2 := by
    intro k
    have h1 : latAdd (liftSite y) (latScale (n : ℤ) k) = torusLatticeEquiv n (y, k) := rfl
    rw [h1, ← hp, (torusLatticeEquiv n).injective.eq_iff, Prod.ext_iff]
  have hproj : projTorus n p = yk.1 := rfl
  rw [hproj]
  by_cases hy : y = yk.1
  · rw [tsum_eq_single yk.2 (fun k hk => by
      rw [ite_eq_right]; rw [hiff]; exact fun h => hk h.2)]
    rw [ite_eq_left ((hiff _).mpr ⟨hy, rfl⟩), ite_eq_left hy]
  · rw [ite_eq_right hy]
    have h0 : ∀ k : LatticeSite,
        (if latAdd (liftSite y) (latScale (n : ℤ) k) = p then (1 : ℝ) else 0) = 0 := fun k => by
      rw [ite_eq_right]; rw [hiff]; exact fun h => hy h.1
    simp [h0]

lemma summable_fold_single (n : ℕ) [NeZero n] (p : LatticeSite) (y : TorusSite n) :
    Summable (fun k : LatticeSite =>
      if latAdd (liftSite y) (latScale (n : ℤ) k) = p then (1 : ℝ) else 0) := by
  have hinj : ∀ k k' : LatticeSite, latAdd (liftSite y) (latScale (n : ℤ) k) = p →
      latAdd (liftSite y) (latScale (n : ℤ) k') = p → k = k' := by
    intro k k' h h'
    have : torusLatticeEquiv n (y, k) = torusLatticeEquiv n (y, k') := h.trans h'.symm
    exact (Prod.ext_iff.mp ((torusLatticeEquiv n).injective this)).2
  by_cases h : ∃ k : LatticeSite, latAdd (liftSite y) (latScale (n : ℤ) k) = p
  · obtain ⟨k₀, hk₀⟩ := h
    refine summable_of_ne_finset_zero (s := {k₀}) fun k hk => ?_
    rw [ite_eq_right]
    intro hk'
    exact hk (by simpa using hinj k k₀ hk' hk₀)
  · push Not at h
    have : (fun k : LatticeSite =>
        if latAdd (liftSite y) (latScale (n : ℤ) k) = p then (1 : ℝ) else 0) = fun _ => 0 := by
      funext k; rw [ite_eq_right (h k)]
    rw [this]; exact summable_zero

/-- Horizontal and vertical unit steps of the torus, indexed as in `unitAxisStep`. -/
lemma projTorus_axis (n : ℕ) [NeZero n] (x : TorusSite n) (j : Fin 2) :
    projTorus n ((liftSite x).1 + (unitAxisStep j).1, (liftSite x).2 + (unitAxisStep j).2) =
      x + if j = 1 then stepY n else stepX n := by
  fin_cases j <;> ext <;> simp [projTorus, liftSite, unitAxisStep, stepX, stepY]

lemma projTorus_lift (n : ℕ) [NeZero n] (x : TorusSite n) : projTorus n (liftSite x) = x := by
  ext <;> simp [projTorus, liftSite]

/-- The first two rows of the folded edge operator are `√c₀` times the torus differences. -/
lemma torusXAt_direct {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h n : ℕ)
    [NeZero n] (j : Fin 2) (x y : TorusSite n) :
    torusXAt fam h n (⟨j.1, by omega⟩, x) y = Real.sqrt fam.c0 *
      ((if y = x + (if j = 1 then stepY n else stepX n) then 1 else 0) - if y = x then 1 else 0) := by
  unfold torusXAt
  simp_rw [fam.X_direct h j]
  rw [tsum_mul_left, Summable.tsum_sub (summable_fold_single n _ y) (summable_fold_single n _ y),
    tsum_fold_single, tsum_fold_single, projTorus_axis, projTorus_lift]

/-- At depth zero the last two rows are `√(1 - c₀)` times the torus differences. -/
lemma torusXAt_aux_zero {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (n : ℕ)
    [NeZero n] (j : Fin 2) (x y : TorusSite n) :
    torusXAt fam 0 n (⟨j.1 + 2, by omega⟩, x) y = Real.sqrt (1 - fam.c0) *
      ((if y = x + (if j = 1 then stepY n else stepX n) then 1 else 0) - if y = x then 1 else 0) := by
  have hker : ∀ v : LatticeSite, fam.X_ker 0 (⟨j.1 + 2, by omega⟩, liftSite x) v =
      Real.sqrt (1 - fam.c0) *
        ((if v = ((liftSite x).1 + (unitAxisStep j).1, (liftSite x).2 + (unitAxisStep j).2)
            then 1 else 0) - if v = liftSite x then 1 else 0) := by
    intro v
    rw [fam.X_aux 0 j]
    simp_rw [fam.ell_zero]
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
    have h1 : (v.1 - (liftSite x).1 - (unitAxisStep j).1, v.2 - (liftSite x).2 - (unitAxisStep j).2)
        = ((0, 0) : ℤ × ℤ) ↔
        v = ((liftSite x).1 + (unitAxisStep j).1, (liftSite x).2 + (unitAxisStep j).2) := by
      rw [Prod.ext_iff, Prod.ext_iff]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;>
        simp only at h1 h2 ⊢ <;> omega
    have h2 : (v.1 - (liftSite x).1, v.2 - (liftSite x).2) = ((0, 0) : ℤ × ℤ) ↔ v = liftSite x := by
      rw [Prod.ext_iff, Prod.ext_iff]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;>
        simp only at h1 h2 ⊢ <;> omega
    simp only [true_and, h1, h2]
    split_ifs <;> ring
  unfold torusXAt
  simp_rw [hker]
  rw [tsum_mul_left, Summable.tsum_sub (summable_fold_single n _ y) (summable_fold_single n _ y),
    tsum_fold_single, tsum_fold_single, projTorus_axis, projTorus_lift]

lemma sum_difference_smul {N n : ℕ} [NeZero n] (c : ℝ) (x z : TorusSite n)
    (A : TorusSite n → Matrix (Fin N) (Fin N) ℂ) :
    ∑ y : TorusSite n, ((c * ((if y = z then 1 else 0) - if y = x then 1 else 0) : ℝ) : ℂ) • (A y - 1)
      = (c : ℂ) • (A z - A x) := by
  have h : ∀ y : TorusSite n,
      ((c * ((if y = z then 1 else 0) - if y = x then 1 else 0) : ℝ) : ℂ) • (A y - 1) =
      (if y = z then (c : ℂ) • (A y - 1) else 0) - if y = x then (c : ℂ) • (A y - 1) else 0 := by
    intro y
    split_ifs <;> simp
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← smul_sub]; congr 1; abel

lemma frobNormSq_real_smul_def {N : ℕ} (r : ℝ) (A : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq ((r : ℂ) • A) = r ^ 2 * frobNormSq A := by
  unfold frobNormSq frobInner
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul, Complex.star_def, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul,
    Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma frobNormSq_nonneg_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ frobNormSq A := by
  have h : frobNormSq A = ∑ j : Fin N, ∑ i : Fin N, Complex.normSq (A i j) := by
    unfold frobNormSq frobInner
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp [Complex.normSq_apply]
  rw [h]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma chordDist_sq_def (M : PCMGroupRep) (u v : M.G) :
    M.chordDist u v ^ 2 = frobNormSq (M.ρ u - M.ρ v) := by
  unfold PCMGroupRep.chordDist
  rw [Real.sq_sqrt (frobNormSq_nonneg_def _)]

lemma chordDist_symm_def (M : PCMGroupRep) (u v : M.G) : M.chordDist u v = M.chordDist v u := by
  have h : frobNormSq (M.ρ u - M.ρ v) = frobNormSq (M.ρ v - M.ρ u) := by
    have h1 := frobNormSq_real_smul_def (-1) (M.ρ v - M.ρ u)
    have h2 : ((-1 : ℝ) : ℂ) • (M.ρ v - M.ρ u) = M.ρ u - M.ρ v := by
      push_cast; rw [neg_one_smul]; abel
    rw [h2] at h1; rw [h1]; ring
  unfold PCMGroupRep.chordDist
  rw [h]

/-- The masked chord energy, a sum over bonds. -/
noncomputable def maskedChordEnergy (M : PCMGroupRep) (n : ℕ) [NeZero n] (t R c : ℝ)
    (V : TorusConfig M n) : ℝ :=
  ∑ e : TorusBond n, if printedBondMask M n t R V e then c * torusBondChord M n V e ^ 2 / 2 else 0

/-- At depth zero the second part of the energy is the masked multiple of the chord energy. -/
lemma auxEnergy_zero {M : PCMGroupRep} {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (n : ℕ) [NeZero n] (t : ℝ)
    (V : TorusConfig M n) :
    auxEnergy fam 0 n t V = maskedChordEnergy M n t (maskLen fam) (1 - fam.c0) V := by
  have hrow : ∀ (j : Fin 2) (x : TorusSite n),
      frobNormSq (∑ y : TorusSite n,
        (torusXAt fam 0 n (⟨j.1 + 2, by omega⟩, x) y : ℂ) • (M.ρ (V y) - 1)) =
      (1 - fam.c0) * torusBondChord M n V (x, decide (j = 1)) ^ 2 := by
    intro j x
    simp_rw [torusXAt_aux_zero]
    rw [sum_difference_smul (Real.sqrt (1 - fam.c0)) x (x + if j = 1 then stepY n else stepX n)
      (fun y => M.ρ (V y)), frobNormSq_real_smul_def,
      Real.sq_sqrt (by linarith [fam.hc0_le_one])]
    unfold torusBondChord torusEdgeChord
    rw [chordDist_symm_def, chordDist_sq_def]
    by_cases hj : j = 1 <;> simp [hj]
  unfold auxEnergy maskedChordEnergy
  simp_rw [hrow]
  rw [Finset.mul_sum, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fin.sum_univ_two, Fintype.sum_bool, add_comm]
  simp only [Fin.isValue, zero_ne_one, decide_false, decide_true]
  split_ifs <;> ring

/-! #### Invariance of the masked chord energy under the square group -/

/-- Exchange of the two coordinates of a torus site. -/
def swapSite {n : ℕ} (x : TorusSite n) : TorusSite n := (x.2, x.1)

/-- Exchange of the two coordinates of a bond. -/
def swapBond {n : ℕ} (e : TorusBond n) : TorusBond n := (swapSite e.1, !e.2)

lemma swapBond_involutive {n : ℕ} (e : TorusBond n) : swapBond (swapBond e) = e := by
  rcases e with ⟨⟨x1, x2⟩, b⟩; simp [swapBond, swapSite]

lemma swapBond_ends {n : ℕ} (e : TorusBond n) :
    bondEnd1 (swapBond e) = swapSite (bondEnd1 e) ∧ bondEnd2 (swapBond e) = swapSite (bondEnd2 e) := by
  rcases e with ⟨⟨x1, x2⟩, b⟩
  cases b <;> simp [swapBond, swapSite, bondEnd1, bondEnd2, stepX, stepY]

lemma torusSiteDist_swap (n : ℕ) (x y : TorusSite n) :
    torusSiteDist n (swapSite x) (swapSite y) = torusSiteDist n x y := by
  unfold torusSiteDist swapSite; exact add_comm _ _

lemma symmBondDist_swap (n : ℕ) (e f : TorusBond n) :
    symmBondDist n (swapBond e) (swapBond f) = symmBondDist n e f := by
  have hinj : swapBond e = swapBond f ↔ e = f :=
    ⟨fun h => by have := congrArg swapBond h; simpa [swapBond_involutive] using this, fun h => h ▸ rfl⟩
  have hd : endpointMinDist n (swapBond e) (swapBond f) = endpointMinDist n e f := by
    unfold endpointMinDist
    rw [(swapBond_ends e).1, (swapBond_ends e).2, (swapBond_ends f).1, (swapBond_ends f).2]
    simp only [torusSiteDist_swap]
  unfold symmBondDist
  simp only [hinj, hd]

lemma torusBondChord_swap (M : PCMGroupRep) (n : ℕ) [NeZero n] (V : TorusConfig M n)
    (e : TorusBond n) :
    torusBondChord M n (fun x => V (swapSite x)) (swapBond e) = torusBondChord M n V e := by
  have h1 : ∀ (W : TorusConfig M n) (f : TorusBond n),
      torusBondChord M n W f = M.chordDist (W (bondEnd1 f)) (W (bondEnd2 f)) := fun W f => rfl
  rw [h1, h1, (swapBond_ends e).1, (swapBond_ends e).2]
  rfl

lemma printedBondMask_swap (M : PCMGroupRep) (n : ℕ) [NeZero n] (t R : ℝ) (V : TorusConfig M n)
    (e : TorusBond n) :
    printedBondMask M n t R (fun x => V (swapSite x)) (swapBond e) = printedBondMask M n t R V e := by
  unfold printedBondMask
  congr 1; apply propext; constructor
  · intro h f
    have hf := h (swapBond f)
    rwa [torusBondChord_swap, symmBondDist_swap] at hf
  · intro h f
    have hf := h (swapBond f)
    rw [← torusBondChord_swap M n V (swapBond f), swapBond_involutive] at hf
    have hd : symmBondDist n (swapBond e) f = symmBondDist n e (swapBond f) := by
      conv_lhs => rw [← swapBond_involutive f]
      exact symmBondDist_swap n e (swapBond f)
    rwa [hd]

lemma maskedChordEnergy_swap (M : PCMGroupRep) (n : ℕ) [NeZero n] (t R c : ℝ) (V : TorusConfig M n) :
    maskedChordEnergy M n t R c (fun x => V (swapSite x)) = maskedChordEnergy M n t R c V := by
  unfold maskedChordEnergy
  refine Finset.sum_bij (fun e _ => swapBond e) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro e₁ _ e₂ _ h
    have := congrArg swapBond h; simpa [swapBond_involutive] using this
  · intro e _; exact ⟨swapBond e, Finset.mem_univ _, swapBond_involutive e⟩
  · intro e _
    have hc := torusBondChord_swap M n V (swapBond e)
    rw [swapBond_involutive] at hc
    have hm := printedBondMask_swap M n t R V (swapBond e)
    rw [swapBond_involutive] at hm
    rw [hc, hm]

lemma maskedChordEnergy_reflect (M : PCMGroupRep) (n : ℕ) [NeZero n] (t R c : ℝ)
    (V : TorusConfig M n) :
    maskedChordEnergy M n t R c (fun x => V (reflectXSite x)) = maskedChordEnergy M n t R c V := by
  unfold maskedChordEnergy
  refine Finset.sum_bij (fun e _ => reflectXBond e) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro e₁ _ e₂ _ h
    have := congrArg reflectXBond h; simpa [reflectXBond_involutive] using this
  · intro e _; exact ⟨reflectXBond e, Finset.mem_univ _, reflectXBond_involutive e⟩
  · intro e _
    have hc := torusBondChord_reflectX M n V (reflectXBond e)
    rw [reflectXBond_involutive] at hc
    have hm := printedBondMask_reflectX M n t R V (reflectXBond e)
    rw [reflectXBond_involutive] at hm
    rw [hc, hm]

lemma maskedChordEnergy_square (M : PCMGroupRep) (n : ℕ) [NeZero n] (t R c : ℝ)
    (V : TorusConfig M n) (g : Fin 8) :
    maskedChordEnergy M n t R c (fun x => V (squareAct 0 g x)) = maskedChordEnergy M n t R c V := by
  have ha := maskedChordEnergy_reflect M n t R c
  have hs := maskedChordEnergy_swap M n t R c
  have e1 : ∀ x : TorusSite n, squareAct 0 1 x = reflectXSite (swapSite x) := fun x => by
    simp [squareAct, reflectXSite, swapSite]
  have e2 : ∀ x : TorusSite n,
      squareAct 0 2 x = reflectXSite (swapSite (reflectXSite (swapSite x))) := fun x => by
    simp [squareAct, reflectXSite, swapSite]
  have e3 : ∀ x : TorusSite n, squareAct 0 3 x = swapSite (reflectXSite x) := fun x => by
    simp [squareAct, reflectXSite, swapSite]
  have e4 : ∀ x : TorusSite n, squareAct 0 4 x = swapSite (reflectXSite (swapSite x)) := fun x => by
    simp [squareAct, reflectXSite, swapSite]
  have e5 : ∀ x : TorusSite n, squareAct 0 5 x = swapSite x := fun x => by
    simp [squareAct, swapSite]
  have e6 : ∀ x : TorusSite n, squareAct 0 6 x = reflectXSite x := fun x => by
    simp [squareAct, reflectXSite]
  have e7 : ∀ x : TorusSite n,
      squareAct 0 7 x = reflectXSite (swapSite (reflectXSite x)) := fun x => by
    simp [squareAct, reflectXSite, swapSite]
  fin_cases g
  · rfl
  · change maskedChordEnergy M n t R c (fun x => V (squareAct 0 1 x)) = _
    simp_rw [e1]
    rw [hs (fun x => V (reflectXSite x)), ha]
  · change maskedChordEnergy M n t R c (fun x => V (squareAct 0 2 x)) = _
    simp_rw [e2]
    rw [hs (fun x => V (reflectXSite (swapSite (reflectXSite x)))),
      ha (fun x => V (reflectXSite (swapSite x))), hs (fun x => V (reflectXSite x)), ha]
  · change maskedChordEnergy M n t R c (fun x => V (squareAct 0 3 x)) = _
    simp_rw [e3]
    rw [ha (fun x => V (swapSite x)), hs]
  · change maskedChordEnergy M n t R c (fun x => V (squareAct 0 4 x)) = _
    simp_rw [e4]
    rw [hs (fun x => V (swapSite (reflectXSite x))), ha (fun x => V (swapSite x)), hs]
  · change maskedChordEnergy M n t R c (fun x => V (squareAct 0 5 x)) = _
    simp_rw [e5]
    rw [hs]
  · change maskedChordEnergy M n t R c (fun x => V (squareAct 0 6 x)) = _
    simp_rw [e6]
    rw [ha]
  · change maskedChordEnergy M n t R c (fun x => V (squareAct 0 7 x)) = _
    simp_rw [e7]
    rw [ha (fun x => V (reflectXSite (swapSite x))), hs (fun x => V (reflectXSite x)), ha]

/-- At depth zero the retained energy is the printed one, `printedH0Energy`. -/
lemma kinEnergy_zero {M : PCMGroupRep} {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (d0 : ℝ) (n : ℕ) [NeZero n] (t : ℝ)
    (V : TorusConfig M n) :
    kinEnergy fam d0 0 n t V = printedH0Energy M n fam.c0 d0 t (maskLen fam) V := by
  have hr : printedH0Energy M n fam.c0 d0 t (maskLen fam) V =
      (∑ e : TorusBond n, printedEdgeS fam.c0 d0 t (torusBondChord M n V e)) +
        maskedChordEnergy M n t (maskLen fam) (1 - fam.c0) V := Finset.sum_add_distrib
  rw [hr]
  unfold kinEnergy
  simp_rw [auxEnergy_zero, maskedChordEnergy_square]
  unfold printedDirectEnergy
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have h1 : ∑ e : TorusBond n, printedEdgeS fam.c0 d0 t (torusBondChord M n V e) =
      ∑ x : TorusSite n,
        (let rx := torusEdgeChord M V x (stepX n)
         let ry := torusEdgeChord M V x (stepY n)
         (if rx ≤ t then (fam.c0 / 2) * rx ^ 2 else d0 * t * rx) +
         (if ry ≤ t then (fam.c0 / 2) * ry ^ 2 else d0 * t * ry)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_bool, add_comm]
    unfold printedEdgeS torusBondChord
    simp only [Bool.false_eq_true, ite_false, ite_true]
    congr 1 <;> split_ifs <;> ring
  rw [h1, nsmul_eq_mul]
  push_cast
  ring

/-- The energy vanishes at a constant configuration equal to the identity. -/
lemma kinEnergy_one {M : PCMGroupRep} {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (d0 : ℝ) (h n : ℕ) [NeZero n] {t : ℝ}
    (ht : 0 ≤ t) : kinEnergy fam d0 h n t (fun _ : TorusSite n => (1 : M.G)) = 0 := by
  have hf : frobNormSq (0 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) = 0 := by
    simp [frobNormSq, frobInner]
  unfold kinEnergy auxEnergy printedDirectEnergy torusEdgeChord
  simp [chordDist_self', ht, hf]

lemma auxEnergy_nonneg {M : PCMGroupRep} {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h n : ℕ) [NeZero n] (t : ℝ)
    (V : TorusConfig M n) : 0 ≤ auxEnergy fam h n t V := by
  unfold auxEnergy
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun e _ => ?_)
  split_ifs
  · exact frobNormSq_nonneg_def _
  · exact le_rfl

/-- Lower bound of `v1.tex:1318`, uniform in the depth and the period. -/
lemma kinEnergy_lower {M : PCMGroupRep} {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) {d0 : ℝ} (hd0 : 0 < d0)
    (hd0_lt : d0 < fam.c0 / 16) (h n : ℕ) [NeZero n] {t : ℝ} (ht : 0 < t) (V : TorusConfig M n) :
    d0 * torusCappedChordSum M t V ≤ kinEnergy fam d0 h n t V := by
  have haux : 0 ≤ (1 / 8 : ℝ) * ∑ g : Fin 8, auxEnergy fam h n t (fun x => V (squareAct 0 g x)) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun g _ => auxEnergy_nonneg fam h n t _)
  have hc : d0 ≤ fam.c0 / 2 := by linarith [fam.hc0]
  have hS : ∀ r : ℝ, d0 * min (r ^ 2) (t * r) ≤
      if r ≤ t then (fam.c0 / 2) * r ^ 2 else d0 * t * r := by
    intro r
    have h1 := printedEdgeS_ge_d0_min (c0 := fam.c0) (r := r) hd0.le hc ht.le
    unfold printedEdgeS at h1
    split_ifs at h1 ⊢
    · linarith
    · exact h1
  have hdir : d0 * torusCappedChordSum M t V ≤ printedDirectEnergy M fam.c0 d0 n t V := by
    unfold torusCappedChordSum printedDirectEnergy
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [mul_add]
    exact add_le_add (hS _) (hS _)
  unfold kinEnergy
  linarith

end PCMMassGap
