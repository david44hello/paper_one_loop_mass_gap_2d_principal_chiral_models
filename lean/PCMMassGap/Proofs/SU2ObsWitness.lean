-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Proofs.GroupObservationKernel

/-!
# Explicit Non-Vacuous `SU(2)` Witness for `GroupObsSpec` (§3 "Observation")

Constructs an explicit, non-vacuous `GroupObsSpec (suNGroupRep 2 h2) 2` using the exact
quaternion nearest-point projection onto `SU(2) ⊂ M_2(ℂ)` inside the `δ = 1 / 2` tube (with
fallback `1` outside the tube, including at `A = 0`), proving `Nonempty (GroupObsSpec ...)` and
confirming that the fixed tube-local `GroupObsSpec` interface is inhabited.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

private lemma su2_entry_relations (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    g.1 1 1 = star (g.1 0 0) ∧
    g.1 0 1 = -star (g.1 1 0) ∧
    Complex.normSq (g.1 0 0) + Complex.normSq (g.1 1 0) = 1 := by
  have hU : g.1ᴴ * g.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp g.prop.1
  have hdet : g.1.det = 1 := g.prop.2
  rw [Matrix.det_fin_two] at hdet
  let adj : Matrix (Fin 2) (Fin 2) ℂ := ![![g.1 1 1, -g.1 0 1], ![-g.1 1 0, g.1 0 0]]
  have hmul : g.1 * adj = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp only [adj, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte, mul_neg]
    · linear_combination hdet
    · ring
    · ring
    · linear_combination hdet
  have hadj_eq : g.1ᴴ = adj := by
    calc g.1ᴴ = g.1ᴴ * 1 := (Matrix.mul_one _).symm
      _ = g.1ᴴ * (g.1 * adj) := by rw [hmul]
      _ = (g.1ᴴ * g.1) * adj := (Matrix.mul_assoc _ _ _).symm
      _ = adj := by rw [hU, Matrix.one_mul]
  have h00 : star (g.1 0 0) = g.1 1 1 := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hadj_eq
    simpa [adj, Matrix.conjTranspose_apply] using this
  have h10 : star (g.1 0 1) = -g.1 1 0 := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hadj_eq
    simpa [adj, Matrix.conjTranspose_apply] using this
  have h01 : g.1 0 1 = -star (g.1 1 0) := by
    have := congrArg star h10
    simpa using this
  have hnorm : Complex.normSq (g.1 0 0) + Complex.normSq (g.1 1 0) = 1 := by
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) hU
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.one_apply,
      ↓reduceIte, Complex.one_re, Complex.add_re, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im] at h0
    simp only [Complex.normSq_apply]
    linarith
  exact ⟨h00.symm, h01, hnorm⟩

private noncomputable def quatA (A : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (A 0 0 + star (A 1 1)) / 2

private noncomputable def quatB (A : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (A 1 0 - star (A 0 1)) / 2

private noncomputable def quatR (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  Real.sqrt (Complex.normSq (quatA A) + Complex.normSq (quatB A))

private lemma frobNormSq_fin2_su2 (A : Matrix (Fin 2) (Fin 2) ℂ)
    (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    frobNormSq (A - g.1) =
      frobNormSq A + 2 -
        4 * ((quatA A).re * (g.1 0 0).re + (quatA A).im * (g.1 0 0).im +
             (quatB A).re * (g.1 1 0).re + (quatB A).im * (g.1 1 0).im) := by
  obtain ⟨h11, h01, hnorm⟩ := su2_entry_relations g
  unfold frobNormSq frobInner quatA quatB
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.sub_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.normSq_apply, h11, h01, Complex.neg_re, Complex.neg_im] at hnorm ⊢
  nlinarith

private lemma frobNormSq_diff_ge_quat (A : Matrix (Fin 2) (Fin 2) ℂ)
    (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    2 * (((quatA A).re - (g.1 0 0).re) ^ 2 + ((quatA A).im - (g.1 0 0).im) ^ 2 +
         ((quatB A).re - (g.1 1 0).re) ^ 2 + ((quatB A).im - (g.1 1 0).im) ^ 2) ≤
      frobNormSq (A - g.1) := by
  obtain ⟨h11, h01, _⟩ := su2_entry_relations g
  unfold frobNormSq frobInner quatA quatB
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.sub_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    h11, h01, Complex.neg_re, Complex.neg_im]
  nlinarith [sq_nonneg ((A 0 0).re - (A 1 1).re), sq_nonneg ((A 0 0).im + (A 1 1).im),
    sq_nonneg ((A 1 0).re + (A 0 1).re), sq_nonneg ((A 1 0).im - (A 0 1).im)]

private noncomputable def su2Proj (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  if hr : 0 < quatR A then
    let r : ℂ := (quatR A : ℂ)
    let u : ℂ := quatA A / r
    let v : ℂ := quatB A / r
    let M : Matrix (Fin 2) (Fin 2) ℂ := ![![u, -star v], ![v, star u]]
    have hnorm : Complex.normSq u + Complex.normSq v = 1 := by
      have hr2 : quatR A ^ 2 = Complex.normSq (quatA A) + Complex.normSq (quatB A) :=
        Real.sq_sqrt (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      have hns_r : Complex.normSq r = quatR A ^ 2 := by
        simp [r, Complex.normSq_ofReal, sq]
      simp only [u, v, map_div₀, hns_r]
      have hpos : quatR A ^ 2 ≠ 0 := (sq_pos_of_pos hr).ne'
      field_simp [hpos]
      linarith
    have hdet : M.det = 1 := by
      rw [Matrix.det_fin_two]
      simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul, sub_neg_eq_add]
      have hu : u * star u = (Complex.normSq u : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]
      have hv : star v * v = (Complex.normSq v : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj]
      rw [hu, hv, ← Complex.ofReal_add, hnorm, Complex.ofReal_one]
    have hunit : M ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']
      ext i j
      rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
      fin_cases i <;> fin_cases j <;>
        simp only [M, Matrix.one_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
      · have hu : star u * u = (Complex.normSq u : ℂ) := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj]
        have hv : star v * v = (Complex.normSq v : ℂ) := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj]
        rw [hu, hv, ← Complex.ofReal_add, hnorm, Complex.ofReal_one]
      · ring
      · simp only [star_neg, star_star]; ring
      · have hu : u * star u = (Complex.normSq u : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj]
        have hv : v * star v = (Complex.normSq v : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj]
        simp only [star_neg, star_star]
        rw [neg_mul_neg, hv, hu, ← Complex.ofReal_add, add_comm, hnorm, Complex.ofReal_one]
    ⟨M, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨hunit, hdet⟩⟩
  else
    1

/-- Explicit non-vacuous witness proving `GroupObsSpec (suNGroupRep 2 h2) 2` is inhabited
(`δ = 1 / 2`, uniform block weights `1 / 4`, quaternion projection inside the tube, fallback `1`
at `A = 0` and outside the tube). -/
public theorem su2_groupObsSpec_nonempty :
    Nonempty (GroupObsSpec (suNGroupRep 2 (by norm_num)) 2) := by
  have hr_pos_of_tube : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ),
      (∃ g : Matrix.specialUnitaryGroup (Fin 2) ℂ, frobNormSq (A - g.1) < (1 / 2 : ℝ) ^ 2) →
      0 < quatR A := by
    rintro A ⟨g, hg⟩
    have hq := frobNormSq_diff_ge_quat A g
    obtain ⟨_, _, hnorm⟩ := su2_entry_relations g
    simp only [Complex.normSq_apply] at hnorm
    have hsum_pos : 0 < Complex.normSq (quatA A) + Complex.normSq (quatB A) := by
      simp only [Complex.normSq_apply]
      by_contra hle
      push Not at hle
      have ha1 : (quatA A).re = 0 := by nlinarith [sq_nonneg (quatA A).re, sq_nonneg (quatA A).im, sq_nonneg (quatB A).re, sq_nonneg (quatB A).im]
      have ha2 : (quatA A).im = 0 := by nlinarith [sq_nonneg (quatA A).re, sq_nonneg (quatA A).im, sq_nonneg (quatB A).re, sq_nonneg (quatB A).im]
      have hb1 : (quatB A).re = 0 := by nlinarith [sq_nonneg (quatA A).re, sq_nonneg (quatA A).im, sq_nonneg (quatB A).re, sq_nonneg (quatB A).im]
      have hb2 : (quatB A).im = 0 := by nlinarith [sq_nonneg (quatA A).re, sq_nonneg (quatA A).im, sq_nonneg (quatB A).re, sq_nonneg (quatB A).im]
      rw [ha1, ha2, hb1, hb2] at hq
      nlinarith
    exact Real.sqrt_pos.mpr hsum_pos
  have hinner_le : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (g : Matrix.specialUnitaryGroup (Fin 2) ℂ),
      0 < quatR A →
      ((quatA A).re * (g.1 0 0).re + (quatA A).im * (g.1 0 0).im +
       (quatB A).re * (g.1 1 0).re + (quatB A).im * (g.1 1 0).im) ≤ quatR A := by
    intro A g hr
    obtain ⟨_, _, hnorm⟩ := su2_entry_relations g
    simp only [Complex.normSq_apply] at hnorm
    have hr2 : quatR A ^ 2 = Complex.normSq (quatA A) + Complex.normSq (quatB A) :=
      Real.sq_sqrt (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    simp only [Complex.normSq_apply] at hr2
    have hcs :
        ((quatA A).re * (g.1 0 0).re + (quatA A).im * (g.1 0 0).im +
         (quatB A).re * (g.1 1 0).re + (quatB A).im * (g.1 1 0).im) ^ 2 ≤ quatR A ^ 2 := by
      rw [hr2]
      have h1 :
          ((quatA A).re * (quatA A).re + (quatA A).im * (quatA A).im +
           ((quatB A).re * (quatB A).re + (quatB A).im * (quatB A).im)) *
          ((g.1 0 0).re * (g.1 0 0).re + (g.1 0 0).im * (g.1 0 0).im +
           ((g.1 1 0).re * (g.1 1 0).re + (g.1 1 0).im * (g.1 1 0).im)) -
          ((quatA A).re * (g.1 0 0).re + (quatA A).im * (g.1 0 0).im +
           (quatB A).re * (g.1 1 0).re + (quatB A).im * (g.1 1 0).im) ^ 2 =
          ((quatA A).re * (g.1 0 0).im - (quatA A).im * (g.1 0 0).re) ^ 2 +
          ((quatA A).re * (g.1 1 0).re - (quatB A).re * (g.1 0 0).re) ^ 2 +
          ((quatA A).re * (g.1 1 0).im - (quatB A).im * (g.1 0 0).re) ^ 2 +
          ((quatA A).im * (g.1 1 0).re - (quatB A).re * (g.1 0 0).im) ^ 2 +
          ((quatA A).im * (g.1 1 0).im - (quatB A).im * (g.1 0 0).im) ^ 2 +
          ((quatB A).re * (g.1 1 0).im - (quatB A).im * (g.1 1 0).re) ^ 2 := by ring
      nlinarith [sq_nonneg ((quatA A).re * (g.1 0 0).im - (quatA A).im * (g.1 0 0).re),
        sq_nonneg ((quatA A).re * (g.1 1 0).re - (quatB A).re * (g.1 0 0).re),
        sq_nonneg ((quatA A).re * (g.1 1 0).im - (quatB A).im * (g.1 0 0).re),
        sq_nonneg ((quatA A).im * (g.1 1 0).re - (quatB A).re * (g.1 0 0).im),
        sq_nonneg ((quatA A).im * (g.1 1 0).im - (quatB A).im * (g.1 0 0).im),
        sq_nonneg ((quatB A).re * (g.1 1 0).im - (quatB A).im * (g.1 1 0).re)]
    nlinarith
  have hproj_val : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ), 0 < quatR A →
      ((quatA A).re * ((su2Proj A).1 0 0).re + (quatA A).im * ((su2Proj A).1 0 0).im +
       (quatB A).re * ((su2Proj A).1 1 0).re + (quatB A).im * ((su2Proj A).1 1 0).im) = quatR A := by
    intro A hr
    have h00 : (su2Proj A).1 0 0 = quatA A / (quatR A : ℂ) := by
      unfold su2Proj; simp [hr]
    have h10 : (su2Proj A).1 1 0 = quatB A / (quatR A : ℂ) := by
      unfold su2Proj; simp [hr]
    rw [h00, h10]
    simp only [Complex.div_ofReal_re, Complex.div_ofReal_im]
    have hr2 : quatR A ^ 2 = Complex.normSq (quatA A) + Complex.normSq (quatB A) :=
      Real.sq_sqrt (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    simp only [Complex.normSq_apply] at hr2
    field_simp [hr.ne']
    linarith
  refine ⟨{
    b_wt := fun _ => (1 / 4 : ℝ)
    hb_nonneg := fun _ => by norm_num
    hb_sum := by
      rw [Finset.sum_const, Finset.card_univ]
      norm_num
    C_wt := 1
    hC_wt_pos := by norm_num
    hb_upper := fun _ => by norm_num
    δ := 1 / 2
    hδ_pos := by norm_num
    proj := su2Proj
    proj_nearest := by
      intro A hA g
      dsimp only [suNGroupRep] at A hA g ⊢
      have hr := hr_pos_of_tube A hA
      change frobNormSq (A - (su2Proj A).1) ≤ frobNormSq (A - g.1)
      rw [frobNormSq_fin2_su2 A (su2Proj A), frobNormSq_fin2_su2 A g, hproj_val A hr]
      linarith [hinner_le A g hr]
    proj_unique := by
      intro A hA g₁ g₂ hg₁ hg₂
      dsimp only [suNGroupRep] at A hA g₁ g₂ hg₁ hg₂ ⊢
      have hr := hr_pos_of_tube A hA
      have hval_eq : ∀ g : Matrix.specialUnitaryGroup (Fin 2) ℂ,
          (∀ g' : Matrix.specialUnitaryGroup (Fin 2) ℂ,
            frobNormSq (A - g.1) ≤ frobNormSq (A - g'.1)) →
          g = su2Proj A := by
        intro g hg
        have hle := hg (su2Proj A)
        rw [frobNormSq_fin2_su2 A g, frobNormSq_fin2_su2 A (su2Proj A), hproj_val A hr] at hle
        have hdot : (quatA A).re * (g.1 0 0).re + (quatA A).im * (g.1 0 0).im +
            (quatB A).re * (g.1 1 0).re + (quatB A).im * (g.1 1 0).im = quatR A := by
          linarith [hinner_le A g hr]
        obtain ⟨h11, h01, hnorm⟩ := su2_entry_relations g
        obtain ⟨hp11, hp01, _⟩ := su2_entry_relations (su2Proj A)
        simp only [Complex.normSq_apply] at hnorm
        have hr2 : quatR A ^ 2 = Complex.normSq (quatA A) + Complex.normSq (quatB A) :=
          Real.sq_sqrt (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
        simp only [Complex.normSq_apply] at hr2
        have h00_p : (su2Proj A).1 0 0 = quatA A / (quatR A : ℂ) := by unfold su2Proj; simp [hr]
        have h10_p : (su2Proj A).1 1 0 = quatB A / (quatR A : ℂ) := by unfold su2Proj; simp [hr]
        have hsq0 :
            ((quatA A).re - quatR A * (g.1 0 0).re) ^ 2 +
            ((quatA A).im - quatR A * (g.1 0 0).im) ^ 2 +
            ((quatB A).re - quatR A * (g.1 1 0).re) ^ 2 +
            ((quatB A).im - quatR A * (g.1 1 0).im) ^ 2 = 0 := by
          linear_combination -hr2 + quatR A ^ 2 * hnorm - 2 * quatR A * hdot
        have heq_u_re : (g.1 0 0).re = (quatA A).re / quatR A := by
          have : (quatA A).re - quatR A * (g.1 0 0).re = 0 := by
            nlinarith only [hsq0, sq_nonneg ((quatA A).re - quatR A * (g.1 0 0).re),
              sq_nonneg ((quatA A).im - quatR A * (g.1 0 0).im),
              sq_nonneg ((quatB A).re - quatR A * (g.1 1 0).re),
              sq_nonneg ((quatB A).im - quatR A * (g.1 1 0).im)]
          field_simp [hr.ne']; linarith only [this]
        have heq_u_im : (g.1 0 0).im = (quatA A).im / quatR A := by
          have : (quatA A).im - quatR A * (g.1 0 0).im = 0 := by
            nlinarith only [hsq0, sq_nonneg ((quatA A).re - quatR A * (g.1 0 0).re),
              sq_nonneg ((quatA A).im - quatR A * (g.1 0 0).im),
              sq_nonneg ((quatB A).re - quatR A * (g.1 1 0).re),
              sq_nonneg ((quatB A).im - quatR A * (g.1 1 0).im)]
          field_simp [hr.ne']; linarith only [this]
        have heq_v_re : (g.1 1 0).re = (quatB A).re / quatR A := by
          have : (quatB A).re - quatR A * (g.1 1 0).re = 0 := by
            nlinarith only [hsq0, sq_nonneg ((quatA A).re - quatR A * (g.1 0 0).re),
              sq_nonneg ((quatA A).im - quatR A * (g.1 0 0).im),
              sq_nonneg ((quatB A).re - quatR A * (g.1 1 0).re),
              sq_nonneg ((quatB A).im - quatR A * (g.1 1 0).im)]
          field_simp [hr.ne']; linarith only [this]
        have heq_v_im : (g.1 1 0).im = (quatB A).im / quatR A := by
          have : (quatB A).im - quatR A * (g.1 1 0).im = 0 := by
            nlinarith only [hsq0, sq_nonneg ((quatA A).re - quatR A * (g.1 0 0).re),
              sq_nonneg ((quatA A).im - quatR A * (g.1 0 0).im),
              sq_nonneg ((quatB A).re - quatR A * (g.1 1 0).re),
              sq_nonneg ((quatB A).im - quatR A * (g.1 1 0).im)]
          field_simp [hr.ne']; linarith only [this]
        have hu_eq : g.1 0 0 = (su2Proj A).1 0 0 := by
          rw [h00_p]; apply Complex.ext <;> simp [Complex.div_ofReal_re, Complex.div_ofReal_im, heq_u_re, heq_u_im]
        have hv_eq : g.1 1 0 = (su2Proj A).1 1 0 := by
          rw [h10_p]; apply Complex.ext <;> simp [Complex.div_ofReal_re, Complex.div_ofReal_im, heq_v_re, heq_v_im]
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j
        · exact hu_eq
        · change g.1 0 1 = (su2Proj A).1 0 1; rw [h01, hp01, hv_eq]
        · exact hv_eq
        · change g.1 1 1 = (su2Proj A).1 1 1; rw [h11, hp11, hu_eq]
      rw [hval_eq g₁ hg₁, hval_eq g₂ hg₂]
  }⟩

end PCMMassGap
