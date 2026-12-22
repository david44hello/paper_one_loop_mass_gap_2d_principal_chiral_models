-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumShortExpCut30B
public import PCMMassGap.Proofs.SectionThreeVacuumLawPolCum30B
import Mathlib

/-!
# Section 3, the vacuum part: the polynomials of the vertices at one anchor

* `vacr_ev_sub`: two fields that differ only at letters of large weight give almost the same polynomial.
* `vacr_far`: letters outside of `regTor` have the weight `exp(ε (R' - 2))`.
* `vacr_pol_poly`: the polynomials are polynomials of degree at most six in the field on the ball.
* `vacr_pol_unit`: their size on the unit cube, and the effect of the far sites.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical Filter

/-! ### 1. Fields that differ at letters of large weight -/

section Sub

variable {Λ : Type} {ζ ζ' u w : Λ → ℝ} {S E : ℝ}

lemma vacr_le_mprod (hu : ∀ x, 1 ≤ u x) {l : List Λ} {x : Λ} (hx : x ∈ l) : u x ≤ mprod u l := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [mprod_cons]
    have ha := hu a
    have hl := one_le_mprod hu l
    rcases List.mem_cons.mp hx with h | h
    · rw [h]; nlinarith
    · have := ih h
      nlinarith [hu x]

lemma vacr_mprod_congr {l : List Λ} (h : ∀ x ∈ l, ζ x = ζ' x) : mprod ζ l = mprod ζ' l := by
  unfold mprod; rw [List.map_congr_left h]

lemma vacr_mprod_sub (hu : ∀ x, 1 ≤ u x) (huw : ∀ x, u x * u x = w x) (hS : 1 ≤ S) (hE : 0 < E)
    (h : ∀ x, |ζ x| ≤ S * u x) (h' : ∀ x, |ζ' x| ≤ S * u x) (hd : ∀ x, ζ x ≠ ζ' x → E ≤ u x) {n : ℕ} (l : List Λ)
    (hn : l.length ≤ n) : |mprod ζ l - mprod ζ' l| ≤ 2 * S ^ n * E⁻¹ * mprod w l := by
  have hu0 : ∀ x, 0 ≤ u x := fun x => zero_le_one.trans (hu x)
  have hw : mprod w l = mprod u l * mprod u l := by
    clear hn
    induction l with
    | nil => simp
    | cons a l ih => rw [mprod_cons, mprod_cons, ih, ← huw]; ring
  have hU := one_le_mprod hu l
  have hS0 : 0 < S := by linarith
  by_cases hall : ∀ x ∈ l, ζ x = ζ' x
  · rw [vacr_mprod_congr hall, sub_self, abs_zero, hw]; positivity
  · push Not at hall
    obtain ⟨x, hx, hne⟩ := hall
    have h1 : E ≤ mprod u l := (hd x hne).trans (vacr_le_mprod hu hx)
    have h2 : ∀ {ξ : Λ → ℝ}, (∀ x, |ξ x| ≤ S * u x) → |mprod ξ l| ≤ S ^ n * mprod u l := fun hξ =>
      (abs_mprod_le hξ l).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hS hn) (by linarith))
    have h3 : 1 ≤ E⁻¹ * mprod u l := by rw [inv_mul_eq_div, le_div_iff₀ hE]; linarith
    calc _ ≤ |mprod ζ l| + |mprod ζ' l| := abs_sub _ _
      _ ≤ 2 * (S ^ n * mprod u l) := by linarith [h2 h, h2 h']
      _ ≤ 2 * (S ^ n * mprod u l) * (E⁻¹ * mprod u l) := le_mul_of_one_le_right (by positivity) h3
      _ = _ := by rw [hw]; ring

/-- Two fields that differ only at letters of large weight. -/
lemma vacr_ev_sub {P : Fam Λ} {A B : ℝ} (hA : 0 ≤ A) (hu : ∀ x, 1 ≤ u x) (huw : ∀ x, u x * u x = w x)
    (hP : P.NormLe A w B) (hS : 1 ≤ S) (hE : 0 < E) (h : ∀ x, |ζ x| ≤ S * u x) (h' : ∀ x, |ζ' x| ≤ S * u x)
    (hd : ∀ x, ζ x ≠ ζ' x → E ≤ u x) {n : ℕ} (hn : ∀ i, (P.m i).length ≤ n) :
    ‖P.ev ζ‖ ≤ B * S ^ n ∧ ‖P.ev ζ - P.ev ζ'‖ ≤ B * (2 * S ^ n * E⁻¹) := by
  have hw1 : ∀ x, 1 ≤ w x := fun x => by rw [← huw]; exact one_le_mul_of_one_le_of_one_le (hu x) (hu x)
  have hw0 : ∀ x, 0 ≤ w x := fun x => zero_le_one.trans (hw1 x)
  have hle : ∀ {ξ : Λ → ℝ}, (∀ x, |ξ x| ≤ S * u x) → ∀ x, |ξ x| ≤ S * w x := fun hξ x =>
    (hξ x).trans (mul_le_mul_of_nonneg_left (by
      rw [← huw]; exact le_mul_of_one_le_right (zero_le_one.trans (hu x)) (hu x)) (by linarith))
  have h1 := hP.norm_ev_le_deg hA hw1 hn hS (hle h)
  have h2 := hP.norm_ev_le_deg hA hw1 hn hS (hle h')
  refine ⟨h1.2, ?_⟩
  have h3 : P.ev ζ - P.ev ζ' = ∑' i, (P.term ζ i - P.term ζ' i) := (h1.1.tsum_sub h2.1).symm
  have hS0 : 0 < S := by linarith
  have h4 : ∀ i, ‖P.term ζ i - P.term ζ' i‖ ≤ (pairNorm A (P.a i) * mprod w (P.m i)) * (2 * S ^ n * E⁻¹) := fun i => by
    unfold Fam.term
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    calc _ ≤ (2 * S ^ n * E⁻¹ * mprod w (P.m i)) * pairNorm A (P.a i) :=
          mul_le_mul (vacr_mprod_sub hu huw hS hE h h' hd _ (hn i)) (norm_le_pairNorm hA _) (norm_nonneg _) (by
            have := mprod_nonneg hw0 (P.m i); positivity)
      _ = _ := by ring
  have hsum := (hP.summable hA hw0).mul_right (2 * S ^ n * E⁻¹)
  rw [h3]
  refine (tsum_of_norm_bounded hsum.hasSum h4).trans ?_
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (Real.tsum_le_of_sum_le
    (fun i => mul_nonneg (pairNorm_nonneg hA _) (mprod_nonneg hw0 _)) hP) (by positivity)

end Sub

/-! ### 2. Letters outside of `regTor` -/

lemma vacr_lwt_sq {d : ℕ} (L : ℕ) (τ : ℝ) (p : LatticeSite) (x : Leg d) :
    lwt L (τ / 2) p x * lwt L (τ / 2) p x = lwt L τ p x := by
  unfold lwt; rw [← Real.exp_add]; congr 1; ring

/-- The block of a site is not much farther than the site. -/
lemma vacr_blk_dist {L : ℕ} [NeZero L] (z : LatticeSite) : latDist 0 (blk L z) ≤ latDist 0 z / L + 2 := by
  have hL : (0 : ℤ) < L := by exact_mod_cast NeZero.pos L
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have key : ∀ a : ℤ, L * |a / (L : ℤ)| ≤ |a| + L := fun a => by
    have h1 := Int.emod_add_mul_ediv a L
    have h2 := Int.emod_nonneg a hL.ne'
    have h3 := Int.emod_lt_of_pos a hL
    rw [← abs_of_pos hL, ← abs_mul, abs_of_pos hL]
    rw [abs_le]
    constructor
    · linarith [neg_abs_le a]
    · linarith [le_abs_self a]
  have h1 : L * (|z.1 / (L : ℤ)| + |z.2 / (L : ℤ)|) ≤ |z.1| + |z.2| + 2 * L := by linarith [key z.1, key z.2]
  have h2 : (L : ℝ) * latDist 0 (blk L z) ≤ latDist 0 z + 2 * L := by
    unfold latDist blk coarseOfFine
    simp only [Prod.fst_zero, Prod.snd_zero, zero_sub, abs_neg]
    exact_mod_cast h1
  rw [← sub_le_iff_le_add, le_div_iff₀ hLR]
  linarith

section Step

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : VacData M σ) {m : ℕ} [NeZero m]

lemma vacr_cut_cases (O : TorusSite m) (Y : TorusSite m → Fin M.dim → ℝ)
    (Z : EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim)) (x : Leg M.dim) :
    shFld 𝒟.L (cen O) (zFld (L := 𝒟.L) Y (𝒟.cutZ m O Z)) x = shFld 𝒟.L (cen O) (zFld (L := 𝒟.L) Y Z) x ∨
      shFld 𝒟.L (cen O) (zFld (L := 𝒟.L) Y (𝒟.cutZ m O Z)) x = 0 := by
  rcases x with p | p
  · exact Or.inl rfl
  · by_cases h : projTorus (m * 𝒟.L) (shF 𝒟.L (cen O) p).1 ∈ 𝒟.regTor m O
    · exact Or.inl (VacData.cutZ_of_mem (𝒟 := 𝒟) (p := (projTorus (m * 𝒟.L) (shF 𝒟.L (cen O) p).1, p.2)) h Z)
    · exact Or.inr (VacData.cutZ_of_notMem (𝒟 := 𝒟) (p := (projTorus (m * 𝒟.L) (shF 𝒟.L (cen O) p).1, p.2)) h Z)

/-- **Far letters have a large weight.** -/
lemma vacr_far {ε : ℝ} (hε : 0 ≤ ε) (O : TorusSite m) (Y : TorusSite m → Fin M.dim → ℝ)
    (Z : EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim)) (x : Leg M.dim)
    (hx : shFld 𝒟.L (cen O) (zFld (L := 𝒟.L) Y Z) x ≠ shFld 𝒟.L (cen O) (zFld (L := 𝒟.L) Y (𝒟.cutZ m O Z)) x) :
    Real.exp (ε * ((𝒟.R' : ℝ) - 2)) ≤ lwt 𝒟.L ε 0 x := by
  rcases x with p | p
  · exact absurd rfl hx
  · have h : projTorus (m * 𝒟.L) (shF 𝒟.L (cen O) p).1 ∉ 𝒟.regTor m O := fun h => hx
      (VacData.cutZ_of_mem (𝒟 := 𝒟) (p := (projTorus (m * 𝒟.L) (shF 𝒟.L (cen O) p).1, p.2)) h Z).symm
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hε)
    change (𝒟.R' : ℝ) - 2 ≤ latDist 0 p.1 / 𝒟.L
    by_contra hcon
    push Not at hcon
    refine h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    have h1 : latDist 0 (blk 𝒟.L p.1) ≤ 𝒟.R' := by linarith [vacr_blk_dist (L := 𝒟.L) p.1]
    change torusSiteDist m O (blockOfFine m 𝒟.L (projTorus (m * 𝒟.L) (latAdd p.1 (latScale (𝒟.L : ℤ) (cen O))))) ≤ _
    rw [block_proj, blk_add]
    have h2 : torusSiteDist m (projTorus m (cen O)) (projTorus m (latAdd (blk 𝒟.L p.1) (cen O))) ≤ 𝒟.R' := by
      refine torusSiteDist_le_lat _ _ ?_
      have h3 := latDist_add_oc 0 (blk 𝒟.L p.1) (cen O)
      rw [show latAdd 0 (cen O) = cen O by simp [latAdd]] at h3
      rw [h3]; exact h1
    rwa [projTorus_cen] at h2

/-! ### 3. The polynomials at one anchor -/

variable {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {spec : GroupObsSpec M 𝒟.L} {τ β : ℝ}
  {s : DI M 𝒟.L σ β} {B r : ℝ} {V : Fin 4 → Fam (Leg M.dim)}

/-- The polynomials of the vertices are polynomials in the field on the ball, of degree at most six. -/
lemma vacr_pol_poly (hτ : 0 ≤ τ) (hV : VertexOrders M T 𝒟.fam spec s τ B r V) (O : TorusSite m)
    (Z : EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim)) :
    ∃ p : MvPolynomial ({x // x ∈ 𝒟.ball} × Fin M.dim) ℝ, p.totalDegree ≤ 6 ∧
      ∀ y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ, 𝒟.polAt m V y O Z = p.eval fun i => y i.1 i.2 := by
  let v : (TorusSite m × Fin M.dim → ℝ) → (TorusSite (m * 𝒟.L) × Fin M.dim → ℝ) → ℝ := fun Y Z =>
    ∑ j : Fin 4, 𝒟.g ^ ((j : ℕ) + 1) * ((V j).ev fun x => Sum.elim Y Z (legCls 𝒟.L m (cen O) x)).1
  have hv : PolyIn 6 v := PolyIn.sum fun j => ((coef_polyIn hV hτ (cen O) j).mono (by omega)).const_mul _
  obtain ⟨J, _, p, l, h1, h2⟩ := hv
  obtain ⟨q, hq1, hq2⟩ := vacq_subst (m := m) 𝒟 (∑ j, MvPolynomial.C (mprod (fun q => Z q) (l j)) * p j)
  refine ⟨q, hq1.trans ?_, fun y => ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun j _ => (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact h1 j
  · have h3 : 𝒟.polAt m V y O Z = v (𝒟.extTor m y) fun q => Z q := by
      unfold VacData.polAt
      exact Finset.sum_congr rfl fun j _ => by rw [legCls_eq]; rfl
    rw [hq2, h3, h2, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul, MvPolynomial.eval_C, mul_comm]

/-- Size of the polynomials on the unit cube, and the effect of the far sites. -/
lemma vacr_pol_unit (hτ : 0 ≤ τ) (hV : VertexOrders M T 𝒟.fam spec s τ B r V) (hB : 0 ≤ B) (hg : 𝒟.g ≤ 1)
    (O : TorusSite m) (Z : EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim))
    {y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ} (hy : ∀ x a, |y x a| ≤ 1) :
    |𝒟.polAt m V y O Z| ≤ 4 * 𝒟.g * B * (2 + Real.sqrt (zQ (L := 𝒟.L) (τ / 2) Z O)) ^ 6 ∧
      |𝒟.polAt m V y O Z - 𝒟.polAt m V y O (𝒟.cutZ m O Z)| ≤
        8 * B * (Real.exp τ * Real.exp (-(τ / 2 * 𝒟.R'))) * (2 + Real.sqrt (zQ (L := 𝒟.L) (τ / 2) Z O)) ^ 6 := by
  have hτ2 : 0 ≤ τ / 2 := by positivity
  have hg0 := vacq_g_nonneg (𝒟 := 𝒟)
  set S := 2 + Real.sqrt (zQ (L := 𝒟.L) (τ / 2) Z O) with hS
  have hS2 : 2 ≤ S := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hS1 : 1 ≤ S := by linarith
  set E := Real.exp (τ / 2 * ((𝒟.R' : ℝ) - 2)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hEinv : E⁻¹ = Real.exp τ * Real.exp (-(τ / 2 * 𝒟.R')) := by
    rw [hE, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  have hu : ∀ x : Leg M.dim, 1 ≤ lwt 𝒟.L (τ / 2) 0 x := fun x => one_le_lwt 𝒟.L hτ2 0 x
  set ζ := shFld 𝒟.L (cen O) (zFld (L := 𝒟.L) (𝒟.torY m y) Z) with hζ
  set ζ' := shFld 𝒟.L (cen O) (zFld (L := 𝒟.L) (𝒟.torY m y) (𝒟.cutZ m O Z)) with hζ'
  have h1 : ∀ x, |ζ x| ≤ S * lwt 𝒟.L (τ / 2) 0 x := fun x =>
    (zFld_weight hτ2 zero_le_one (vacq_torY_le 𝒟 zero_le_one hy) Z O x).trans
      (mul_le_mul_of_nonneg_right (by rw [hS]; linarith) (zero_le_one.trans (hu x)))
  have h2 : ∀ x, |ζ' x| ≤ S * lwt 𝒟.L (τ / 2) 0 x := fun x => by
    rcases vacr_cut_cases 𝒟 O (𝒟.torY m y) Z x with h | h
    · rw [hζ', h]; exact h1 x
    · rw [hζ', h, abs_zero]; exact mul_nonneg (by linarith) (zero_le_one.trans (hu x))
  have hd : ∀ x, ζ x ≠ ζ' x → E ≤ lwt 𝒟.L (τ / 2) 0 x := fun x hx => vacr_far 𝒟 hτ2 O _ Z x hx
  have key := fun j => vacr_ev_sub s.hA hu (vacr_lwt_sq 𝒟.L τ 0) (hV.norm j) hS1 hE0 h1 h2 hd (n := 6)
    fun i => by have := (hV.len j i).1; omega
  have hgj : ∀ j : Fin 4, 𝒟.g ^ ((j : ℕ) + 1) ≤ 𝒟.g := fun j => by
    rw [pow_succ]; exact mul_le_of_le_one_left hg0 (pow_le_one₀ hg0 hg)
  have hsum : ∀ (a : Fin 4 → ℝ) (c : ℝ), (∀ j, |a j| ≤ c) → |∑ j : Fin 4, 𝒟.g ^ ((j : ℕ) + 1) * a j| ≤ 4 * (𝒟.g * c) := by
    intro a c ha
    calc _ ≤ ∑ j : Fin 4, |𝒟.g ^ ((j : ℕ) + 1) * a j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin 4, 𝒟.g * c := Finset.sum_le_sum fun j _ => by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hg0 _)]
          exact mul_le_mul (hgj j) (ha j) (abs_nonneg _) hg0
      _ = _ := by simp
  constructor
  · have h3 := hsum (fun j => ((V j).ev ζ).1) (B * S ^ 6) fun j => (norm_fst_le _).trans (key j).1
    refine le_trans (le_of_eq rfl) (h3.trans (le_of_eq (by ring)))
  · have h3 := hsum (fun j => ((V j).ev ζ - (V j).ev ζ').1) (B * (2 * S ^ 6 * E⁻¹)) fun j =>
      (norm_fst_le _).trans (key j).2
    have h4 : 𝒟.polAt m V y O Z - 𝒟.polAt m V y O (𝒟.cutZ m O Z) =
        ∑ j : Fin 4, 𝒟.g ^ ((j : ℕ) + 1) * ((V j).ev ζ - (V j).ev ζ').1 := by
      unfold VacData.polAt
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [Prod.fst_sub, mul_sub]
    rw [h4, ← hEinv]
    refine h3.trans ?_
    have h5 : 0 ≤ B * (2 * S ^ 6 * E⁻¹) := by positivity
    calc 4 * (𝒟.g * (B * (2 * S ^ 6 * E⁻¹))) ≤ 4 * (1 * (B * (2 * S ^ 6 * E⁻¹))) := by gcongr
      _ = _ := by ring

end Step

end PCMMassGap
