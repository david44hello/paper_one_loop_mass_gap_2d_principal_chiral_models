-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitAlphaH30B
import Mathlib

/-!
# Section 3, the canonical orbit: `α_h`, isotropy of the affine form

The part of degree two of the second order, at affine fields, is invariant under the adjoint action and the square group. So it is a
multiple of the square of the slopes, and `alp_trace` gives the factor.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Filter

section Form

variable {d : ℕ} {A B ρ : ℝ} {P : Fam (CLeg d)}

lemma alpAff_le (hρ : 0 < ρ) (A₁ A₂ : Fin d → ℝ) : ∃ S : ℝ, 1 ≤ S ∧ ∀ y : CLeg d, |alpAff A₁ A₂ y| ≤ S * cwt ρ y := by
  set W : ℝ := ∑ a, (|A₁ a| + |A₂ a|) with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨W * ρ⁻¹ + 1, by have : 0 ≤ W * ρ⁻¹ := by positivity
                          linarith, fun y => ?_⟩
  have h1 : |A₁ y.2| + |A₂ y.2| ≤ W :=
    Finset.single_le_sum (f := fun a => |A₁ a| + |A₂ a|) (fun _ _ => by positivity) (Finset.mem_univ y.2)
  have h2 := alpLen_le_cwt hρ y
  have h3 : |(y.1.1 : ℝ)| ≤ alpLen y.1 := by simpa [alpCo] using alpCo_le false y.1
  have h4 : |(y.1.2 : ℝ)| ≤ alpLen y.1 := by simpa [alpCo] using alpCo_le true y.1
  have hl := alpLen_nonneg y.1
  have hc := (cwt_pos ρ y).le
  unfold alpAff
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  calc _ ≤ alpLen y.1 * |A₁ y.2| + alpLen y.1 * |A₂ y.2| :=
        add_le_add (mul_le_mul_of_nonneg_right h3 (abs_nonneg _)) (mul_le_mul_of_nonneg_right h4 (abs_nonneg _))
    _ = alpLen y.1 * (|A₁ y.2| + |A₂ y.2|) := by ring
    _ ≤ (ρ⁻¹ * cwt ρ y) * W := mul_le_mul h2 h1 (by positivity) (hl.trans h2)
    _ ≤ _ := by nlinarith

variable (hA : 0 ≤ A) (hρ : 0 < ρ) (h : P.NormLe A (cwt ρ) B)

include hA hρ h in
/-- The affine form is a quadratic form: parallelogram identity. -/
lemma alp_aff_para (A₁ A₂ : Fin d → ℝ) :
    ((alpPart 2 P).ev (alpAff A₁ A₂)).1 + ((alpPart 2 P).ev (alpAff (-A₁) A₂)).1 =
      2 * ((alpPart 2 P).ev (alpAff A₁ 0)).1 + 2 * ((alpPart 2 P).ev (alpAff 0 A₂)).1 := by
  obtain ⟨u, v, huv⟩ := alp_two_letters P
  have hev : ∀ X₁ X₂ : Fin d → ℝ,
      (Summable fun k => ((alpPart 2 P).a k).1 * (alpAff X₁ X₂ (u k) * alpAff X₁ X₂ (v k))) ∧
        ((alpPart 2 P).ev (alpAff X₁ X₂)).1 = ∑' k, ((alpPart 2 P).a k).1 * (alpAff X₁ X₂ (u k) * alpAff X₁ X₂ (v k)) :=
    fun X₁ X₂ => by
      obtain ⟨S, -, hS⟩ := alpAff_le hρ X₁ X₂
      exact alp_two_ev hA h huv hS
  rw [(hev A₁ A₂).2, (hev (-A₁) A₂).2, (hev A₁ 0).2, (hev 0 A₂).2, ← (hev A₁ A₂).1.tsum_add (hev (-A₁) A₂).1,
    ← tsum_mul_left, ← tsum_mul_left, ← ((hev A₁ 0).1.mul_left 2).tsum_add ((hev 0 A₂).1.mul_left 2)]
  refine tsum_congr fun k => ?_
  unfold alpAff
  simp only [Pi.neg_apply, Pi.zero_apply]
  ring

include hA hρ h in
/-- The affine form with one slope, by a symmetric matrix. -/
lemma alp_aff_matrix : ∃ b : Fin d → Fin d → ℝ, (∀ a a', b a a' = b a' a) ∧
    ∀ A₁ : Fin d → ℝ, ((alpPart 2 P).ev (alpAff A₁ 0)).1 = ∑ a, ∑ a', b a a' * (A₁ a * A₁ a') := by
  classical
  obtain ⟨u, v, huv⟩ := alp_two_letters P
  let q : (alpPart 2 P).ι → ℝ := fun k => ((alpPart 2 P).a k).1 * (((u k).1.1 : ℝ) * ((v k).1.1 : ℝ))
  let ind : (alpPart 2 P).ι → Fin d → Fin d → ℝ := fun k a a' => (if (u k).2 = a then 1 else 0) * (if (v k).2 = a' then 1 else 0)
  have hqs : Summable fun k => |q k| := by
    obtain ⟨S, -, hS⟩ := alpAff_le hρ (fun _ : Fin d => (1 : ℝ)) 0
    have h1 := (alp_two_ev hA h huv hS).1.abs
    refine h1.congr fun k => ?_
    unfold alpAff; simp [q]
  have hs : ∀ a a', Summable fun k => q k * ind k a a' := fun a a' => by
    refine Summable.of_norm_bounded hqs fun k => ?_
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    simp only [ind]; split_ifs <;> simp
  refine ⟨fun a a' => (∑' k, q k * ind k a a' + ∑' k, q k * ind k a' a) / 2, fun a a' => by ring, fun A₁ => ?_⟩
  obtain ⟨S, -, hS⟩ := alpAff_le hρ A₁ 0
  have h1 : ((alpPart 2 P).ev (alpAff A₁ 0)).1 = ∑ a, ∑ a', (∑' k, q k * ind k a a') * (A₁ a * A₁ a') := by
    rw [(alp_two_ev hA h huv hS).2]
    have h2 : ∀ k, ((alpPart 2 P).a k).1 * (alpAff A₁ 0 (u k) * alpAff A₁ 0 (v k)) =
        ∑ a, ∑ a', q k * ind k a a' * (A₁ a * A₁ a') := fun k => by
      rw [Finset.sum_eq_single (u k).2 (fun a _ ha => Finset.sum_eq_zero fun a' _ => by simp [ind, Ne.symm ha])
        (fun h => absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single (v k).2 (fun a' _ ha => by simp [ind, Ne.symm ha]) (fun h => absurd (Finset.mem_univ _) h)]
      unfold alpAff
      simp only [Pi.zero_apply, q, ind, ite_true]
      ring
    simp only [h2]
    rw [Summable.tsum_finsetSum fun a _ => summable_sum fun a' _ => (hs a a').mul_right _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Summable.tsum_finsetSum fun a' _ => (hs a a').mul_right _]
    exact Finset.sum_congr rfl fun a' _ => tsum_mul_right
  have h3 : ∑ a, ∑ a', (∑' k, q k * ind k a' a) * (A₁ a * A₁ a') = ∑ a, ∑ a', (∑' k, q k * ind k a a') * (A₁ a * A₁ a') := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring
  have h4 : ∑ a, ∑ a', (∑' k, q k * ind k a a' + ∑' k, q k * ind k a' a) / 2 * (A₁ a * A₁ a') =
      (∑ a, ∑ a', (∑' k, q k * ind k a a') * (A₁ a * A₁ a') + ∑ a, ∑ a', (∑' k, q k * ind k a' a) * (A₁ a * A₁ a')) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun a' _ => by ring
  rw [h1, h4, h3]; ring

/-- A field, cut at a distance. -/
noncomputable def alpCut (N : ℕ) (Z : CLeg d → ℝ) (y : CLeg d) : ℝ := if latDist y.1 0 ≤ N then Z y else 0

lemma alpCut_tendsto (Z : CLeg d → ℝ) (y : CLeg d) : ∀ᶠ N : ℕ in atTop, alpCut N Z y = Z y := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (latDist y.1 0)
  refine eventually_atTop.mpr ⟨N₀, fun N hN => ite_eq_left (hN₀.trans (by exact_mod_cast hN))⟩

lemma alpCut_le (N : ℕ) (Z : CLeg d → ℝ) (y : CLeg d) : |alpCut N Z y| ≤ |Z y| := by
  unfold alpCut; split_ifs
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

lemma alpCut_bdd (N : ℕ) (hρ : 0 ≤ ρ) {Z : CLeg d → ℝ} {S : ℝ} (hS : 0 ≤ S) (hZ : ∀ y, |Z y| ≤ S * cwt ρ y) :
    ∃ R : ℝ, ∀ y, |alpCut N Z y| ≤ R := by
  refine ⟨S * Real.exp (ρ * N), fun y => ?_⟩
  unfold alpCut
  split_ifs with h1
  · refine (hZ y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hS)
    rw [latDist_symm_oc]
    exact mul_le_mul_of_nonneg_left h1 hρ
  · rw [abs_zero]; positivity

end Form

section Model

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ β B r : ℝ}
  {s : DI M L σ β} {V : Fin 4 → Fam (Leg M.dim)}

/-- A symmetry of the second order at bounded fields is a symmetry of its part of degree two at fields of exponential growth. -/
lemma alp_two_symm (H : TorCtx M T L fam spec τ) (hV : VertexOrders M T fam spec s τ B r V)
    (F : (CLeg M.dim → ℝ) → CLeg M.dim → ℝ) (hF : ∀ (t : ℝ) Z, F (fun y => t * Z y) = fun y => t * F Z y)
    (hFcut : ∀ (N : ℕ) Z, F (alpCut N Z) = alpCut N (F Z)) {K : ℝ} (hK : 1 ≤ K)
    (hFb : ∀ Z (S : ℝ), 0 ≤ S → (∀ y, |Z y| ≤ S * cwt (τ / 200) y) → ∀ y, |F Z y| ≤ (K * S) * cwt (τ / 200) y)
    (hsymm : ∀ Y : CLeg M.dim → ℝ, (∃ R : ℝ, ∀ y, |Y y| ≤ R) →
      ((kFam L (planeCov fam s.h) V 2).ev (F Y)).1 = ((kFam L (planeCov fam s.h) V 2).ev Y).1)
    {Z : CLeg M.dim → ℝ} {S : ℝ} (hS : 1 ≤ S) (hZ : ∀ y, |Z y| ≤ S * cwt (τ / 200) y) :
    ((alpPart 2 (kFam L (planeCov fam s.h) V 2)).ev (F Z)).1 = ((alpPart 2 (kFam L (planeCov fam s.h) V 2)).ev Z).1 := by
  obtain ⟨⟨B', hB'⟩, -⟩ := alp_kFam_facts H hV
  set P := kFam L (planeCov fam s.h) V 2 with hP
  have hρ : 0 ≤ τ / 200 := by have := H.τ_pos; positivity
  have hS0 : 0 ≤ S := zero_le_one.trans hS
  have hw : ∀ y : CLeg M.dim, 0 ≤ cwt (τ / 200) y := fun y => (cwt_pos _ y).le
  -- cut fields
  have h1 : ∀ N : ℕ, ((alpPart 2 P).ev (alpCut N (F Z))).1 = ((alpPart 2 P).ev (alpCut N Z)).1 := fun N => by
    have hb : ∀ y, |alpCut N Z y| ≤ S * cwt (τ / 200) y := fun y => (alpCut_le N Z y).trans (hZ y)
    obtain ⟨R, hR⟩ := alpCut_bdd N hρ hS0 hZ
    have key : ∀ t : ℝ, (P.ev fun y => t * alpCut N (F Z) y).1 = (P.ev fun y => t * alpCut N Z y).1 := fun t => by
      rw [← hFcut, ← hF]
      exact hsymm _ ⟨|t| * R, fun y => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hR y) (abs_nonneg t)⟩
    have hb' : ∀ y, |alpCut N (F Z) y| ≤ (K * S) * cwt (τ / 200) y := fun y => (alpCut_le N _ y).trans (hFb Z S hS0 hZ y)
    have h0 := key 0
    have h1 := key 1
    have h2 := key 2
    rw [alp_kFam_split H hV hb', alp_kFam_split H hV hb] at h0 h1 h2
    linarith
  have hlen : ∀ i, (alpPart 2 P).a i ≠ 0 → ((alpPart 2 P).m i).length ≤ 2 := fun i _ => (alpPart_homog 2 P i).le
  have h2 := alp_ev_tendsto (l := atTop) s.hA hw (alpPart_normLe 2 hB') hlen (f := fun N => alpCut N Z) (ζ := Z) hS
    (Eventually.of_forall fun N y => (alpCut_le N Z y).trans (hZ y)) fun y =>
      tendsto_const_nhds.congr' ((alpCut_tendsto Z y).mono fun N hN => hN.symm)
  have h3 := alp_ev_tendsto (l := atTop) s.hA hw (alpPart_normLe 2 hB') hlen (f := fun N => alpCut N (F Z)) (ζ := F Z)
    (S := K * S) (one_le_mul_of_one_le_of_one_le hK hS)
    (Eventually.of_forall fun N y => (alpCut_le N _ y).trans (hFb Z S hS0 hZ y)) fun y =>
      tendsto_const_nhds.congr' ((alpCut_tendsto (F Z) y).mono fun N hN => hN.symm)
  have h4 := (continuous_fst.tendsto _).comp h2
  have h5 := (continuous_fst.tendsto _).comp h3
  exact tendsto_nhds_unique h5 (h4.congr fun N => (h1 N).symm)

/-- **The affine form is isotropic**, and its factor is half of `α_h`. -/
theorem alp_iso (H : TorCtx M T L fam spec τ) (hrates : SectionFourRates fam) (hσ : 0 < σ) (hB : 0 ≤ B) (hr : 0 < r)
    (hV : VertexOrders M T fam spec s τ B r V) (hl : s.l.IsInvariant T) (hP : AlpSame T H.six fam s.h s.l.P4)
    (A₁ A₂ : Fin M.dim → ℝ) :
    ((alpPart 2 (kFam L (planeCov fam s.h) V 2)).ev (alpAff A₁ A₂)).1 =
      sectionFourAlpha M T H.six fam s.h / 2 * ∑ a, (A₁ a ^ 2 + A₂ a ^ 2) := by
  obtain ⟨⟨B', hB'⟩, -⟩ := alp_kFam_facts H hV
  set P := kFam L (planeCov fam s.h) V 2 with hPdef
  have hρ : 0 < τ / 200 := by have := H.τ_pos; positivity
  -- the square group
  have hsq : ∀ (g : Fin 8) (X₁ X₂ : Fin M.dim → ℝ), ((alpPart 2 P).ev (cSq g (alpAff X₁ X₂))).1 = ((alpPart 2 P).ev (alpAff X₁ X₂)).1 :=
    fun g X₁ X₂ => by
      obtain ⟨S, hS, hX⟩ := alpAff_le hρ X₁ X₂
      have hd : ∀ x : LatticeSite, latDist (tC g x) 0 = latDist x 0 := fun x => by
        have h1 := latDist_tC g x 0
        have h2 : tC g (0 : LatticeSite) = 0 := by unfold tC; fin_cases g <;> simp [squareAct]
        rwa [h2] at h1
      refine alp_two_symm H hV (cSq g) (fun t Z => rfl) (fun N Z => ?_) (K := 1) le_rfl (fun Z S _ hZ y => ?_)
        (fun Y hY => kFam_turn hB hr H hV hl g 2 hY) hS hX
      · funext y; unfold cSq alpCut; simp only [hd]
      · rw [one_mul]
        have h1 := hZ (tC g y.1, y.2)
        have h2 : cwt (τ / 200) ((tC g y.1, y.2) : CLeg M.dim) = cwt (τ / 200) y := by
          unfold cwt; simp only; rw [latDist_symm_oc, hd, latDist_symm_oc]
        rwa [h2] at h1
  -- reflection and exchange
  have hrefl : ∀ X₁ X₂ : Fin M.dim → ℝ, ((alpPart 2 P).ev (alpAff (-X₁) X₂)).1 = ((alpPart 2 P).ev (alpAff X₁ X₂)).1 := fun X₁ X₂ => by
    rw [← hsq 6 X₁ X₂]
    congr 2; funext y; unfold cSq tC alpAff; simp [squareAct]
  have hswap : ∀ X : Fin M.dim → ℝ, ((alpPart 2 P).ev (alpAff 0 X)).1 = ((alpPart 2 P).ev (alpAff X 0)).1 := fun X => by
    rw [← hsq 5 X 0]
    congr 2; funext y; unfold cSq tC alpAff; simp [squareAct]
  have hsplit : ((alpPart 2 P).ev (alpAff A₁ A₂)).1 = ((alpPart 2 P).ev (alpAff A₁ 0)).1 + ((alpPart 2 P).ev (alpAff A₂ 0)).1 := by
    have h1 := alp_aff_para s.hA hρ hB' A₁ A₂
    rw [hrefl, hswap] at h1
    linarith
  -- the adjoint action
  obtain ⟨b, hbs, hb⟩ := alp_aff_matrix s.hA hρ hB'
  have had : ∀ (u : M.G) (X : Fin M.dim → ℝ), ((alpPart 2 P).ev (alpAff (adAct T u X) 0)).1 = ((alpPart 2 P).ev (alpAff X 0)).1 :=
    fun u X => by
      obtain ⟨S, hS, hX⟩ := alpAff_le hρ X (0 : Fin M.dim → ℝ)
      have h1 : alpAff (adAct T u X) 0 = cAd T u (alpAff X 0) := by
        funext y
        unfold cAd alpAff
        simp only [Pi.zero_apply, mul_zero, add_zero]
        exact (adAct_smul u (y.1.1 : ℝ) X y.2).symm
      rw [h1]
      refine alp_two_symm H hV (cAd T u) (fun t Z => ?_) (fun N Z => ?_) (K := M.dim)
        (by exact_mod_cast M.dim_pos) (fun Z S hS0 hZ y => ?_) (fun Y hY => kFam_ad hB hr H hσ.le hV hl u 2 hY) hS hX
      · funext y; exact adAct_smul u t (fun b => Z (y.1, b)) y.2
      · funext y
        unfold cAd alpCut
        by_cases hy : latDist y.1 0 ≤ N
        · simp only [hy, ite_true]
        · simp only [hy, ite_false]; unfold adAct; simp
      · unfold cAd
        rw [mul_assoc]
        exact abs_adAct_le H.frame u (fun b => hZ (y.1, b)) y.2
  obtain ⟨c, hc⟩ := lst_iso_two H.frame b fun u v w => by
    have h1 := fun X => by have := had u X; rwa [hb, hb] at this
    have e : ∀ X Y : Fin M.dim → ℝ, ∑ a, ∑ a', b a a' * ((X a + Y a) * (X a' + Y a')) =
        ∑ a, ∑ a', b a a' * (X a * X a') + ∑ a, ∑ a', b a a' * (Y a * Y a') + 2 * ∑ a, ∑ a', b a a' * (X a * Y a') := fun X Y => by
      have e1 : ∑ a, ∑ a', b a a' * (Y a * X a') = ∑ a, ∑ a', b a a' * (X a * Y a') := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by rw [hbs a' a]; ring
      have e2 : ∑ a, ∑ a', b a a' * ((X a + Y a) * (X a' + Y a')) = ∑ a, ∑ a', b a a' * (X a * X a') +
          ∑ a, ∑ a', b a a' * (X a * Y a') + ∑ a, ∑ a', b a a' * (Y a * X a') + ∑ a, ∑ a', b a a' * (Y a * Y a') := by
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring
      rw [e2, e1]; ring
    have h2 := h1 fun a => v a + w a
    have h3 : adAct T u (fun a => v a + w a) = fun a => adAct T u v a + adAct T u w a := by
      funext a; unfold adAct; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a' _ => by ring
    rw [h3, e, e, h1 v, h1 w] at h2
    linarith
  have hval : ∀ X : Fin M.dim → ℝ, ((alpPart 2 P).ev (alpAff X 0)).1 = c * ∑ a, X a ^ 2 := fun X => by
    rw [hb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a (fun a' _ ha => by rw [hc, ite_eq_right (Ne.symm ha), zero_mul]) (fun h => absurd (Finset.mem_univ a) h),
      hc, ite_eq_left rfl]
    ring
  -- the factor
  have htr := alp_trace H hrates hσ hB hr hV hl hP
  have hd1 : ∀ a : Fin M.dim, ((alpPart 2 P).ev (alpDir false a)).1 = c := fun a => by
    have e : alpDir false a = alpAff (Pi.single a 1) 0 := by
      funext y; unfold alpDir alpAff alpCo
      by_cases hy : y.2 = a <;> simp [hy]
    rw [e, hval]; simp [Pi.single_apply]
  have hd2 : ∀ a : Fin M.dim, ((alpPart 2 P).ev (alpDir true a)).1 = c := fun a => by
    have e : alpDir true a = alpAff 0 (Pi.single a 1) := by
      funext y; unfold alpDir alpAff alpCo
      by_cases hy : y.2 = a <;> simp [hy]
    rw [e, hswap, hval]; simp [Pi.single_apply]
  rw [Fintype.sum_bool] at htr
  change ∑ a, ((alpPart 2 P).ev (alpDir true a)).1 + ∑ a, ((alpPart 2 P).ev (alpDir false a)).1 = _ at htr
  simp only [hd1, hd2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htr
  have hdim : (0 : ℝ) < M.dim := by exact_mod_cast M.dim_pos
  have hc2 : c = sectionFourAlpha M T H.six fam s.h / 2 := by
    have : (M.dim : ℝ) * (2 * c) = M.dim * sectionFourAlpha M T H.six fam s.h := by linarith
    have := mul_left_cancel₀ hdim.ne' this
    linarith
  rw [hsplit, hval, hval, ← mul_add, ← Finset.sum_add_distrib, hc2]

end Model

end PCMMassGap
