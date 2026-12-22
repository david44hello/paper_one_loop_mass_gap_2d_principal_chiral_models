-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitListsColor30B
import Mathlib

/-!
# Section 3, the canonical orbit: values of lists as polynomials

`lst_rep_color`, `lst_rep_quad`: the value of a list is a polynomial functional. `lst_rep_add`, `lst_rep_smul`: sums and multiples.
`lst_color_of_list`: the list of the value of a color list has at most its norm.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

lemma lst_sum_th {d n : ℕ} (F : Fam (CLeg d)) (f : CLeg d → ℝ) (p : LstIdx F n) :
    ∑ j, f (lst_th F n p j) = ((F.m p.1).map f).sum := by
  have h1 : ((F.m p.1).map f).sum = ∑ i : Fin (F.m p.1).length, f ((F.m p.1).get i) :=
    (Fin.sum_univ_fun_getElem (F.m p.1) f).symm
  rw [h1, ← p.2.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by unfold lst_th; rw [Equiv.symm_apply_apply]

/-! ### 1. Color lists -/

section ColorPart

variable {M : PCMGroupRep} {n : ℕ} {σ A β : ℝ}

/-- A pair of color lists as a family. -/
def lst_lfam (c c' : ColorList M n σ) : Fam (CLeg M.dim) :=
  ⟨(Fin n → Fin M.dim) × (Fin n → LatticeSite), fun p => (c.coeff p, c'.coeff p), fun p => List.ofFn (lst_let p)⟩

lemma lst_mprod_ofFn {Λ : Type} (f : Λ → ℝ) (x : Fin n → Λ) : mprod f (List.ofFn x) = ∏ i, f (x i) := by
  unfold mprod
  rw [List.map_ofFn, List.prod_ofFn]; rfl

lemma lst_lfam_norm (hσ : 0 ≤ σ) (hA : 0 ≤ A) {c c' : ColorList M n σ}
    (hc : ∀ S, ∑ p ∈ S, pairNorm A (c.coeff p, c'.coeff p) * pathWeight σ (pathParam p.2) ≤ β) :
    (lst_lfam c c').NormLe A (cwt σ) β := fun S => by
  refine le_trans (Finset.sum_le_sum fun p _ => ?_) (hc S)
  refine mul_le_mul_of_nonneg_left ?_ (pairNorm_nonneg hA _)
  change mprod (cwt σ) (List.ofFn (lst_let p)) ≤ _
  rw [lst_mprod_ofFn]
  exact lst_W_le_pw hσ (lst_let p)

lemma lst_lfam_ev (hσ : 0 ≤ σ) (hA : 0 ≤ A) {c c' : ColorList M n σ}
    (hc : ∀ S, ∑ p ∈ S, pairNorm A (c.coeff p, c'.coeff p) * pathWeight σ (pathParam p.2) ≤ β) {Y : CLeg M.dim → ℝ}
    (hY : ∃ R : ℝ, ∀ y, |Y y| ≤ R) : (lst_lfam c c').ev Y = (lst_val c Y, lst_val c' Y) := by
  obtain ⟨R, hR⟩ := hY
  have hs : Summable ((lst_lfam c c').term Y) :=
    (lst_lfam_norm hσ hA hc).summable_ev hA (fun y => (cwt_pos σ y).le) (n := n)
      (fun p => by change (List.ofFn (lst_let p)).length = n; simp) (s := |R|)
      fun y => ((hR y).trans (le_abs_self R)).trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_cwt hσ y))
  have hterm : ∀ p, (lst_lfam c c').term Y p =
      (c.coeff p * ∏ i, Y (p.2 i, p.1 i), c'.coeff p * ∏ i, Y (p.2 i, p.1 i)) := fun p => by
    change mprod Y (List.ofFn (lst_let p)) • ((c.coeff p, c'.coeff p) : RPair) = _
    rw [lst_mprod_ofFn]
    ext
    · exact mul_comm _ _
    · exact mul_comm _ _
  ext
  · refine ((hs.hasSum.map (AddMonoidHom.fst ℝ ℝ) continuous_fst).tsum_eq).symm.trans (tsum_congr fun p => ?_)
    rw [Function.comp_apply, hterm]; rfl
  · refine ((hs.hasSum.map (AddMonoidHom.snd ℝ ℝ) continuous_snd).tsum_eq).symm.trans (tsum_congr fun p => ?_)
    rw [Function.comp_apply, hterm]; rfl

lemma lst_lfam_deg (c c' : ColorList M n σ) (p : (lst_lfam c c').ι) : ((lst_lfam c c').m p).length ∈ ({n} : Finset ℕ) := by
  change (List.ofFn (lst_let p)).length ∈ _
  simp

/-- The value of a color list as a polynomial. -/
theorem lst_rep_color (hσ : 0 ≤ σ) (hA : 0 ≤ A) (c c' : ColorList M n σ)
    (hc : ∀ S, ∑ p ∈ S, pairNorm A (c.coeff p, c'.coeff p) * pathWeight σ (pathParam p.2) ≤ β) :
    LstRep {n} A σ β (lst_val c) (lst_val c') :=
  ⟨lst_lfam c c', lst_lfam_norm hσ hA hc, fun p _ => lst_lfam_deg c c' p, fun _ hY => lst_lfam_ev hσ hA hc hY.1⟩

/-- The list of the value of a list has at most its norm, without a constant. -/
theorem lst_color_of_list (hσ : 0 ≤ σ) (hn : n ≤ 6) (hA : 0 ≤ A) (c c' : ColorList M n σ)
    (hc : ∀ S, ∑ p ∈ S, pairNorm A (c.coeff p, c'.coeff p) * pathWeight σ (pathParam p.2) ≤ β)
    (S : Finset ((Fin n → Fin M.dim) × (Fin n → LatticeSite))) :
    ∑ p ∈ S, pairNorm A ((lst_color M n σ (lst_val c)).coeff p, (lst_color M n σ (lst_val c')).coeff p) *
      pathWeight σ (pathParam p.2) ≤ β := by
  refine LstBd.color hA (fun S' => ?_) S
  refine lst_coef_norm (F := lst_lfam c c') (D := {n}) hA hσ (fun k hk => by rw [Finset.mem_singleton.mp hk]; exact hn)
    (lst_lfam_norm hσ hA hc) (fun p _ => lst_lfam_deg c c' p) (fun Y hY => lst_lfam_ev hσ hA hc hY.1)
    (W' := fun p : (Fin n → Fin M.dim) × (Fin n → LatticeSite) => pathWeight σ (pathParam p.2)) (lst_pw_pos σ)
    (fun p => (pathWeight_pathParam_pos σ p.2).le) (fun p => le_of_eq ?_) hc S'
  unfold lst_pw
  congr 1
  unfold pathParam
  congr 1
  refine (lst_sum_th (lst_lfam c c') (fun y => ((|y.1.1| + |y.1.2| : ℤ) : ℝ)) p).trans ?_
  change ((List.ofFn (lst_let p.1)).map _).sum = _
  rw [List.map_ofFn, List.sum_ofFn]; rfl

end ColorPart

/-! ### 2. Sums and multiples -/

section Calc

variable {d : ℕ} {A ρ : ℝ}

/-- Sums of polynomials. -/
theorem lst_rep_add {D₁ D₂ : Finset ℕ} {B₁ B₂ : ℝ} (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hD₁ : ∀ n ∈ D₁, n ≤ 6)
    (hD₂ : ∀ n ∈ D₂, n ≤ 6) {P₁ P₁' P₂ P₂' : (CLeg d → ℝ) → ℝ} (h₁ : LstRep D₁ A ρ B₁ P₁ P₁') (h₂ : LstRep D₂ A ρ B₂ P₂ P₂') :
    LstRep (D₁ ∪ D₂) A ρ (B₁ + B₂) (fun Y => P₁ Y + P₂ Y) fun Y => P₁' Y + P₂' Y := by
  obtain ⟨F₁, hF₁, hd₁, hv₁⟩ := h₁
  obtain ⟨F₂, hF₂, hd₂, hv₂⟩ := h₂
  have hB₁ := hF₁.nonneg
  have hB₂ := hF₂.nonneg
  let G : Bool → Fam (CLeg d) := fun b => if b then F₁ else F₂
  refine ⟨Fam.sigma G, ?_, ?_, fun Y hY => ?_⟩
  · refine Fam.sigma_normLe hA (fun y => (cwt_pos ρ y).le) (b := fun b => if b then B₁ else B₂) (fun b => ?_) fun S => ?_
    · cases b
      · exact hF₂
      · exact hF₁
    · refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun b _ _ => ?_).trans ?_
      · cases b
        · exact hB₂
        · exact hB₁
      · simp
  · rintro ⟨b, i⟩ hi
    cases b
    · exact Finset.mem_union_right _ (hd₂ i hi)
    · exact Finset.mem_union_left _ (hd₁ i hi)
  · have hs : ∀ b, Summable ((G b).term Y) := fun b => by
      cases b
      · exact lst_term_summable hA hρ hD₂ hF₂ hd₂ hY.1
      · exact lst_term_summable hA hρ hD₁ hF₁ hd₁ hY.1
    rw [(Fam.sigma_ev_sum hs).1, Fintype.sum_bool]
    change F₁.ev Y + F₂.ev Y = _
    rw [hv₁ Y hY, hv₂ Y hY]; rfl

/-- Multiples of a polynomial, with a pair of factors. -/
theorem lst_rep_smul {D : Finset ℕ} {B b : ℝ} (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hD : ∀ n ∈ D, n ≤ 6)
    {P P' : (CLeg d → ℝ) → ℝ} (h : LstRep D A ρ B P P') (c c' : ℝ) (hc : pairNorm A (c, c') ≤ b) :
    LstRep D A ρ (b * B) (fun Y => c * P Y) fun Y => c' * P' Y := by
  obtain ⟨F, hF, hd, hv⟩ := h
  refine ⟨F.smul (c, c'), Fam.smul_normLe hA (fun y => (cwt_pos ρ y).le) hc hF, fun i hi => hd i fun h0 => hi ?_,
    fun Y hY => ?_⟩
  · change ((c, c') : RPair) * F.a i = 0
    rw [h0, mul_zero]
  · rw [Fam.smul_ev _ _ _ (lst_term_summable hA hρ hD hF hd hY.1), hv Y hY]; rfl

end Calc

/-! ### 3. Quadratic lists -/

section QuadPart

variable {M : PCMGroupRep} {σ A β : ℝ}

/-- A pair of quadratic lists as a family, one part for each color. -/
def lst_qfam (c c' : FullQuadCoeffSpace σ) : Fam (CLeg M.dim) :=
  Fam.sigma fun a : Fin M.dim =>
    (⟨LatticeSite × LatticeSite, fun rs => (c.coeff rs, c'.coeff rs), fun rs => [(rs.1, a), (rs.2, a)]⟩ : Fam (CLeg M.dim))

lemma lst_exp_le_qw (hσ : 0 ≤ σ) (rs : LatticeSite × LatticeSite) :
    Real.exp (σ * latDist 0 rs.1) * Real.exp (σ * latDist 0 rs.2) ≤ quadPacketWeight σ rs := by
  have hs : (0 : ℝ) ≤ latDist 0 rs.1 + latDist 0 rs.2 := add_nonneg (latDist_nonneg_oc _ _) (latDist_nonneg_oc _ _)
  have h1 : (1 : ℝ) + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ) = 1 + (latDist 0 rs.1 + latDist 0 rs.2) := by
    rw [lst_latDist_zero, lst_latDist_zero]; push_cast; ring
  have h2 : 0 ≤ |((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ)| * pathWeight σ 3 :=
    mul_nonneg (abs_nonneg _) (pathWeight_pos (by norm_num)).le
  unfold quadPacketWeight
  rw [h1]
  refine le_trans ?_ (le_add_of_nonneg_right (by exact_mod_cast h2))
  unfold pathWeight
  rw [← Real.exp_add, ← mul_add]
  refine le_trans ?_ (le_mul_of_one_le_right (Real.exp_pos _).le (one_le_pow₀ (by linarith)))
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hσ)

lemma lst_qfam_norm (hσ : 0 ≤ σ) (hA : 0 ≤ A) {c c' : FullQuadCoeffSpace σ}
    (hc : ∀ S, ∑ rs ∈ S, pairNorm A (c.coeff rs, c'.coeff rs) * quadPacketWeight σ rs ≤ β) :
    (lst_qfam (M := M) c c').NormLe A (cwt σ) (M.dim * β) := by
  have h := Fam.sigma_normLe_fin (κ := Fin M.dim) hA (fun y => (cwt_pos σ y).le) (B := β) (P := fun a : Fin M.dim =>
    (⟨LatticeSite × LatticeSite, fun rs => (c.coeff rs, c'.coeff rs), fun rs => [(rs.1, a), (rs.2, a)]⟩ : Fam (CLeg M.dim)))
    fun a S => ?_
  · rw [Fintype.card_fin] at h; exact h
  · refine le_trans (Finset.sum_le_sum fun rs _ => ?_) (hc S)
    refine mul_le_mul_of_nonneg_left ?_ (pairNorm_nonneg hA _)
    rw [mprod_cons, mprod_cons, mprod_nil, mul_one]
    exact lst_exp_le_qw hσ rs

lemma lst_qval_summable (hσ : 0 ≤ σ) (c : FullQuadCoeffSpace σ) {Y : CLeg M.dim → ℝ} (hY : ∃ R : ℝ, ∀ y, |Y y| ≤ R)
    (a : Fin M.dim) : Summable fun rs : LatticeSite × LatticeSite => c.coeff rs * (Y (rs.1, a) * Y (rs.2, a)) := by
  obtain ⟨R, hR⟩ := hY
  refine Summable.of_norm_bounded (c.summable.mul_right (R * R)) fun rs => ?_
  have h1 : 1 ≤ quadPacketWeight σ rs := le_trans (one_le_mul_of_one_le_of_one_le
    (Real.one_le_exp (mul_nonneg hσ (latDist_nonneg_oc _ _))) (Real.one_le_exp (mul_nonneg hσ (latDist_nonneg_oc _ _))))
    (lst_exp_le_qw hσ rs)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul (le_mul_of_one_le_right (abs_nonneg _) h1)
    (mul_le_mul (hR _) (hR _) (abs_nonneg _) ((abs_nonneg _).trans (hR (rs.1, a)))) (by positivity)
    (mul_nonneg (abs_nonneg _) (by linarith))

lemma lst_qval_eq (hσ : 0 ≤ σ) (c : FullQuadCoeffSpace σ) {Y : CLeg M.dim → ℝ} (hY : ∃ R : ℝ, ∀ y, |Y y| ≤ R) :
    lst_qval c Y = ∑ a, ∑' rs : LatticeSite × LatticeSite, c.coeff rs * (Y (rs.1, a) * Y (rs.2, a)) := by
  unfold lst_qval
  rw [← Summable.tsum_finsetSum fun a _ => lst_qval_summable hσ c hY a]
  exact tsum_congr fun rs => Finset.mul_sum _ _ _

lemma lst_qfam_ev (hσ : 0 ≤ σ) (c c' : FullQuadCoeffSpace σ) {Y : CLeg M.dim → ℝ} (hY : ∃ R : ℝ, ∀ y, |Y y| ≤ R) :
    (lst_qfam c c').ev Y = (lst_qval c Y, lst_qval c' Y) := by
  have hh : ∀ a : Fin M.dim, HasSum ((⟨LatticeSite × LatticeSite, fun rs => (c.coeff rs, c'.coeff rs),
      fun rs => [(rs.1, a), (rs.2, a)]⟩ : Fam (CLeg M.dim)).term Y)
      (∑' rs : LatticeSite × LatticeSite, c.coeff rs * (Y (rs.1, a) * Y (rs.2, a)),
        ∑' rs : LatticeSite × LatticeSite, c'.coeff rs * (Y (rs.1, a) * Y (rs.2, a))) := fun a => by
    have h1 := (lst_qval_summable hσ c hY a).hasSum.prodMk (lst_qval_summable hσ c' hY a).hasSum
    have h2 : (fun rs : LatticeSite × LatticeSite => ((c.coeff rs * (Y (rs.1, a) * Y (rs.2, a)),
        c'.coeff rs * (Y (rs.1, a) * Y (rs.2, a))) : RPair)) = (⟨LatticeSite × LatticeSite,
          fun rs => (c.coeff rs, c'.coeff rs), fun rs => [(rs.1, a), (rs.2, a)]⟩ : Fam (CLeg M.dim)).term Y := by
      funext rs
      unfold Fam.term
      rw [mprod_cons, mprod_cons, mprod_nil, mul_one]
      ext
      · exact mul_comm _ _
      · exact mul_comm _ _
    rw [h2] at h1
    exact h1
  unfold lst_qfam
  rw [(Fam.sigma_ev_sum fun a => (hh a).summable).1, lst_qval_eq hσ c hY, lst_qval_eq hσ c' hY]
  refine (Finset.sum_congr rfl fun a _ => (hh a).tsum_eq).trans ?_
  ext
  · exact Prod.fst_sum
  · exact Prod.snd_sum

/-- The value of a quadratic list as a polynomial. -/
theorem lst_rep_quad (hσ : 0 ≤ σ) (hA : 0 ≤ A) (c c' : FullQuadCoeffSpace σ)
    (hc : ∀ S, ∑ rs ∈ S, pairNorm A (c.coeff rs, c'.coeff rs) * quadPacketWeight σ rs ≤ β) :
    LstRep {2} A σ (M.dim * β) (lst_qval (M := M) c) (lst_qval c') :=
  ⟨lst_qfam c c', lst_qfam_norm hσ hA hc, fun _ _ => Finset.mem_singleton.mpr rfl, fun _ hY => lst_qfam_ev hσ c c' hY.1⟩

end QuadPart

end PCMMassGap
