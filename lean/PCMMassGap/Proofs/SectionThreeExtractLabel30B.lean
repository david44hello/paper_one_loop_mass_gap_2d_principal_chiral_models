-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeExtractSplit30B
public import PCMMassGap.Proofs.SectionThreeExtractPack30B
public import PCMMassGap.Proofs.SectionThreeExtractIso30B
import Mathlib

/-!
# Section 3, extraction: value and affine coefficient of the bulk labels

`[SharpO4, (5.40)]`. From each bulk label its value at the identity and `h S_0` are subtracted, where `h`
is its affine Hessian. The numbers `h` add up to `Δ`, which does not depend on the period. A label that is
long at a period contributes `-h S_0` there.
-/

@[expose] public section

namespace PCMMassGap

namespace Extract

open scoped BigOperators Matrix
open Classical

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-- Labels whose support is admitted and invariant under the square group. -/
def LabIdx (R : ℕ) : Type :=
  {l : Finset LatticeSite × ℕ // BulkShape R l.1 l.2 ∧ ∀ g : Fin 8, l.1.image (squareSym g) = l.1}

lemma sum_subtype_le {α : Type*} {p : α → Prop} {w : α → ℝ} {c : ℝ} (h : ∀ S : Finset α, ∑ l ∈ S, w l ≤ c)
    (S : Finset {l // p l}) : ∑ i ∈ S, w i.1 ≤ c := by
  have := h (S.map (Function.Embedding.subtype p))
  rwa [Finset.sum_map] at this

lemma one_small {t : ℝ} (ht : 0 < t) (X : Finset LatticeSite) :
    (fun _ => (1 : M.G)) ∈ {q | SmallOn M (4 * t) X q} := fun e _ _ => by
  unfold latBondChord
  rw [chordDist_self']; linarith

lemma compS_local (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {q q' : LatticeSite → M.G}
    (h : ∀ x ∈ latticeBall 1, q x = q' x) : compS M T q = compS M T q' := by
  unfold compS relCoord
  congr 1
  refine Finset.sum_congr rfl fun e he => ?_
  rw [h e ((unitSteps_path he).1 (self_mem_path e)), h _ (zero_mem_ball 1)]

lemma measurable_relCoord (_T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (x : LatticeSite)
    (B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : Measurable (rel M B x) := by
  have h : Continuous fun p : M.G × M.G => frobInner B (M.ρ p.1 * (M.ρ p.2)ᴴ - 1) := by
    unfold frobInner
    have h1 : Continuous fun p : M.G × M.G => M.ρ p.1 * (M.ρ p.2)ᴴ - 1 :=
      ((M.ρ_continuous.comp continuous_fst).matrix_mul
        (M.ρ_continuous.comp continuous_snd).matrix_conjTranspose).sub continuous_const
    exact Complex.continuous_re.comp ((continuous_const.matrix_mul h1).matrix_trace)
  exact Continuous.measurable2 (c := fun u v : M.G => frobInner B (M.ρ u * (M.ρ v)ᴴ - 1)) h
    (measurable_pi_apply x) (measurable_pi_apply (0, 0))

lemma measurable_compS (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : Measurable (compS M T) := by
  unfold compS
  exact measurable_const.mul (Finset.measurable_sum _ fun e _ => Finset.measurable_sum _ fun a _ =>
    (measurable_relCoord T e (T a)).pow_const 2)

/-- `S_0` with its mask. -/
noncomputable def maskS (M : PCMGroupRep) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (t : ℝ)
    (q : LatticeSite → M.G) : ℝ := if GoodOn M t (latticeBall 1) q then compS M T q else 0

lemma maskS_local {t : ℝ} {q q' : LatticeSite → M.G} (h : ∀ x ∈ latticeBall 1, q x = q' x) :
    maskS M T t q = maskS M T t q' := by
  unfold maskS
  rw [compS_local T h]
  simp only [goodOn_congr h]

lemma measurable_maskS (t : ℝ) : Measurable (maskS M T t) :=
  Measurable.ite (measurableSet_goodOn _ _) (measurable_compS T) measurable_const

lemma maskS_spin (hT : IsLieFrame M T) (t : ℝ) (u v : M.G) (q : LatticeSite → M.G) :
    maskS M T t (fun x => u * q x * v) = maskS M T t q := by
  unfold maskS; rw [compS_spin hT]; simp only [goodOn_spin]

lemma maskS_sym (t : ℝ) (g : Fin 8) (q : LatticeSite → M.G) :
    maskS M T t (fun x => q (squareSym g x)) = maskS M T t q := by
  unfold maskS; rw [compS_sym]; simp only [goodOn_sym g (ball_image_sym 1 g)]

/-- Terms from the bulk labels of a regular family. -/
theorem exists_labelTerms (hT : IsLieFrame M T) {P H : ℝ} (ht : 0 < terminalCutoff P H)
    {C : ℝ} (hC : 1 ≤ C)
    (hS : ∀ X : Finset LatticeSite, latticeBall 1 ⊆ X → C8Bound M T latNorm (terminalCutoff P H)
      {q | SmallOn M (4 * terminalCutoff P H) X q} (compS M T) (C * terminalCutoff P H ^ 2))
    {L : ℕ} {Cadm A A' B cap₀ : ℝ} {F : ErrFamily M} (hR : 1 ≤ levelRad H)
    (hF : F.Reg T L Cadm P H B cap₀) (hsq : F.SquareShape) (hA0 : 0 ≤ A) (hA'0 : 0 ≤ A')
    (hA : 2 * A ≤ B) (hA' : 2 * A' ≤ B) :
    ∃ (I : Type) (𝒯 : Terms M T (terminalCutoff P H) (levelRad H) A ((2 + 4 * C) * cap₀) A'
        (2 * (2 + 4 * C) * cap₀) I) (Δ : ℝ) (v : ℕ → ℝ),
      |Δ| ≤ 4 * (terminalCutoff P H ^ 2)⁻¹ * cap₀ ∧
      ∀ (n : ℕ) (q : LatticeSite → M.G), ∑' i, 𝒯.g (some n) i q =
        (∑' l : Finset LatticeSite × ℕ, if IsShort n (levelRad H) l.2 ∧ GoodOn M (terminalCutoff P H) l.1 q
          then F.bulk l.1 l.2 q else 0) - v n - Δ * maskS M T (terminalCutoff P H) q := by
  set t := terminalCutoff P H with htdef
  set R := levelRad H with hRdef
  obtain ⟨N, hN0, hN8, hNsum⟩ := hF.bulk_bound
  have hB : 0 ≤ B := by linarith
  -- the affine coefficients
  have hsymm : ∀ (i : LabIdx R) (g : Fin 8) q, F.bulk i.1.1 i.1.2 (fun x => q (squareSym g x)) =
      F.bulk i.1.1 i.1.2 q := fun i g q => by
    have h1 := hF.bulk_square i.1.1 i.1.2 g q
    rw [i.2.2 g] at h1
    exact h1.symm
  choose h hh hhess using fun i : LabIdx R => exists_affine_hessian hT (hN8 i.1.1 i.1.2) ht (one_small ht _)
    (hF.bulk_spin i.1.1 i.1.2) (hsymm i)
  let v : LabIdx R → ℝ := fun i => F.bulk i.1.1 i.1.2 fun _ => 1
  have hv : ∀ i, |v i| ≤ N i.1 := fun i => (hN8 i.1.1 i.1.2).abs_le (one_small ht _)
  have ht2 : 0 < t ^ 2 := by positivity
  have hhS : ∀ i, |h i| * (C * t ^ 2) ≤ 4 * C * N i.1 := fun i => by
    calc |h i| * (C * t ^ 2) ≤ (4 * (t ^ 2)⁻¹ * N i.1) * (C * t ^ 2) := by gcongr; exact hh i
      _ = 4 * C * N i.1 := by field_simp
  have hmS : ∀ q, |maskS M T t q| ≤ C * t ^ 2 := fun q => by
    unfold maskS
    split_ifs with hg
    · exact (hS _ subset_rfl).abs_le (small_of_good ht hg)
    · rw [abs_zero]; positivity
  -- the smooth and the actual values
  let sh : Option ℕ → LabIdx R → Prop := fun k i => ∀ n, k = some n → IsShort n R i.1.2
  let f : Option ℕ → LabIdx R → (LatticeSite → M.G) → ℝ := fun k i q =>
    (if sh k i then F.bulk i.1.1 i.1.2 q - v i else 0) - h i * compS M T q
  let g : Option ℕ → LabIdx R → (LatticeSite → M.G) → ℝ := fun k i q =>
    (if sh k i then (if GoodOn M t i.1.1 q then F.bulk i.1.1 i.1.2 q else 0) - v i else 0) -
      h i * maskS M T t q
  have hsub : ∀ i : LabIdx R, i.1.1 ⊆ i.1.1 ∪ latticeBall 1 := fun i => Finset.subset_union_left
  have hsub1 : ∀ i : LabIdx R, latticeBall 1 ⊆ i.1.1 ∪ latticeBall 1 := fun i => Finset.subset_union_right
  have hdom : ∀ i : LabIdx R, {q : LatticeSite → M.G | SmallOn M (4 * t) (i.1.1 ∪ latticeBall 1) q} ⊆
      {q | SmallOn M (4 * t) i.1.1 q} := fun i q hq e h1 h2 => hq e (hsub i h1) (hsub i h2)
  have hexp : ∀ {a : ℝ}, 0 ≤ a → 2 * a ≤ B → ∀ i : LabIdx R,
      Real.exp (a * ((i.1.2 + 1 : ℕ) : ℝ)) ≤ Real.exp (B * i.1.2) := fun {a} ha hab i => by
    have h1 : (1 : ℝ) ≤ i.1.2 := by exact_mod_cast i.2.1.1
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith
  have hsumN : ∀ {a : ℝ}, 0 ≤ a → 2 * a ≤ B → ∀ (c : ℝ), 0 ≤ c → ∀ S : Finset (LabIdx R),
      ∑ i ∈ S, Real.exp (a * ((i.1.2 + 1 : ℕ) : ℝ)) * (c * N i.1) ≤ c * cap₀ := fun {a} ha hab c hc S => by
    calc ∑ i ∈ S, Real.exp (a * ((i.1.2 + 1 : ℕ) : ℝ)) * (c * N i.1)
        ≤ ∑ i ∈ S, c * (Real.exp (B * i.1.2) * N i.1) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hexp ha hab i) (hN0 _)) hc
      _ ≤ c * cap₀ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_subtype_le hNsum S) hc
  have hloc : ∀ (i : LabIdx R) {q q' : LatticeSite → M.G}, (∀ x ∈ i.1.1 ∪ latticeBall 1, q x = q' x) →
      F.bulk i.1.1 i.1.2 q = F.bulk i.1.1 i.1.2 q' := fun i q q' hq =>
    hF.bulk_local _ _ q q' fun x hx => hq x (hsub i hx)
  let 𝒯 : Terms M T t R A ((2 + 4 * C) * cap₀) A' (2 * (2 + 4 * C) * cap₀) (LabIdx R) :=
    { supp := fun i => i.1.1 ∪ latticeBall 1
      load := fun i => i.1.2 + 1
      f := f
      g := g
      N := fun i => (2 + 4 * C) * N i.1
      K := fun i => (2 + 4 * C) * N i.1
      shape := fun i => ⟨by omega, hsub1 i (zero_mem_ball 1),
        latConnected_union i.2.1.2.2.1 (ball_connected 1),
        i.2.1.2.2.2.union (ball_record R (by omega)) i.2.1.2.1 (zero_mem_ball 1)⟩
      fin := fun X s => by
        refine Set.Finite.of_finite_image (f := Subtype.val)
          (((X.powerset ×ˢ {s - 1} : Finset (Finset LatticeSite × ℕ)).finite_toSet).subset ?_)
          Subtype.val_injective.injOn
        rintro _ ⟨i, ⟨h1, h2⟩, rfl⟩
        refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (h1 ▸ hsub i), ?_⟩)
        rw [Finset.mem_singleton]
        exact Nat.eq_sub_of_add_eq h2
      sq := fun i s => by rw [Finset.image_union, i.2.2, ball_image_sym]
      short := fun n i hs => by
        have h1 : IsShort n R i.1.2 := by
          unfold IsShort at hs ⊢
          refine lt_of_le_of_lt ?_ hs
          gcongr; omega
        have h2 : sh (some n) i = sh none i := by
          simp only [sh, eq_iff_iff]
          exact ⟨fun _ m hm => absurd hm (by simp), fun _ m hm => by
            rw [Option.some.injEq] at hm; exact hm ▸ h1⟩
        exact ⟨by funext q; simp only [f, h2], by funext q; simp only [g, h2]⟩
      f_local := fun k i q q' hq => by
        simp only [f]
        rw [hloc i hq, compS_local T fun x hx => hq x (hsub1 i hx)]
      g_local := fun k i q q' hq => by
        simp only [g]
        rw [hloc i hq, maskS_local fun x hx => hq x (hsub1 i hx)]
        simp only [goodOn_congr fun x hx => hq x (hsub i hx)]
      f_meas := fun k i => by
        have h1 := hF.bulk_meas i.1.1 i.1.2
        exact (Measurable.ite (MeasurableSet.const _) (h1.sub measurable_const) measurable_const).sub
          (measurable_const.mul (measurable_compS T))
      g_meas := fun k i => by
        have h1 := hF.bulk_meas i.1.1 i.1.2
        exact (Measurable.ite (MeasurableSet.const _) ((Measurable.ite (measurableSet_goodOn _ _) h1
          measurable_const).sub measurable_const) measurable_const).sub
          (measurable_const.mul (measurable_maskS t))
      f_spin := fun k i u w q => by simp only [f, hF.bulk_spin, compS_spin hT]
      g_spin := fun k i u w q => by simp only [g, hF.bulk_spin, maskS_spin hT, goodOn_spin]
      f_sym := fun k i s q => by simp only [f, hsymm, compS_sym]
      g_sym := fun k i s q => by simp only [g, hsymm, maskS_sym, goodOn_sym s (i.2.2 s)]
      N_nonneg := fun i => mul_nonneg (by linarith) (hN0 _)
      f_bound := fun k i => by
        have h1 := ((hS _ (hsub1 i)).const_mul (h i))
        have h2 : C8Bound M T latNorm t {q | SmallOn M (4 * t) (i.1.1 ∪ latticeBall 1) q}
            (fun q => if sh k i then F.bulk i.1.1 i.1.2 q - v i else 0) (2 * N i.1) := by
          split_ifs
          · refine (((hN8 i.1.1 i.1.2).weaken (hdom i) le_rfl).sub
              (C8Bound.const (v i))).weaken subset_rfl ?_
            linarith [hv i]
          · exact C8Bound.zero (by linarith [hN0 i.1])
        refine (h2.sub h1).weaken subset_rfl ?_
        linarith [hhS i]
      N_sum := hsumN hA0 hA _ (by linarith)
      g_le := fun k i q => by
        simp only [g]
        have h1 : |if sh k i then (if GoodOn M t i.1.1 q then F.bulk i.1.1 i.1.2 q else 0) - v i else 0| ≤
            2 * N i.1 := by
          split_ifs with h2 h3
          · refine (abs_sub _ _).trans ?_
            linarith [hv i, (hN8 i.1.1 i.1.2).abs_le (small_of_good ht h3)]
          · rw [zero_sub, abs_neg]; linarith [hv i, hN0 i.1]
          · rw [abs_zero]; linarith [hN0 i.1]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul]
        linarith [hhS i, mul_le_mul_of_nonneg_left (hmS q) (abs_nonneg (h i))]
      K_sum := fun S => by
        have h1 := hsumN hA'0 hA' (2 * (2 + 4 * C)) (by linarith) S
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h1
        ring
      g_eq := fun k i q hq => by
        have h1 : GoodOn M t i.1.1 q := fun e h1 h2 => hq e (hsub i h1) (hsub i h2)
        have h2 : GoodOn M t (latticeBall 1) q := fun e h1 h2 => hq e (hsub1 i h1) (hsub1 i h2)
        simp only [f, g, maskS, ite_eq_left h1, ite_eq_left h2]
      f_one := fun i => by
        have h1 : sh none i := fun m hm => absurd hm (by simp)
        simp only [f, ite_eq_left h1, compS_const, v]
        ring
      f_aff := fun i A₁ A₂ => by
        have h1 : sh none i := fun m hm => absurd hm (by simp)
        have h2 : AffHess T A₁ A₂ (F.bulk i.1.1 i.1.2) (h i * slopeSq A₁ A₂) := hhess i A₁ A₂
        have h3 := (h2.sub (AffHess.const (v i))).sub ((affHess_compS (A₁ := A₁) (A₂ := A₂) hT).const_mul (h i))
        simp only [f, ite_eq_left h1]
        exact h3.congr (by ring) }
  have hNs : ∀ S : Finset (LabIdx R), ∑ i ∈ S, N i.1 ≤ cap₀ := fun S =>
    (Finset.sum_le_sum fun i _ => le_mul_of_one_le_left (hN0 _)
      (Real.one_le_exp (mul_nonneg hB (Nat.cast_nonneg _)))).trans (sum_subtype_le hNsum S)
  have hNsm : Summable fun i : LabIdx R => N i.1 := summable_of_sum_le (fun i => hN0 _) hNs
  have hhsm : Summable h := Summable.of_norm_bounded (hNsm.mul_left (4 * (t ^ 2)⁻¹)) hh
  refine ⟨LabIdx R, 𝒯, ∑' i, h i, fun n => ∑' i, if sh (some n) i then v i else 0, ?_, fun n q => ?_⟩
  · refine (norm_tsum_le_tsum_norm hhsm.norm).trans ?_
    refine (hhsm.norm.tsum_le_tsum hh (hNsm.mul_left _)).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hNsm.tsum_le_of_sum_le hNs) (by positivity)
  · let a : Finset LatticeSite × ℕ → ℝ := fun l =>
      if IsShort n R l.2 ∧ GoodOn M t l.1 q then F.bulk l.1 l.2 q else 0
    have hshort : ∀ i, sh (some n) i ↔ IsShort n R i.1.2 := fun i =>
      ⟨fun h1 => h1 n rfl, fun h1 m hm => by rw [Option.some.injEq] at hm; exact hm ▸ h1⟩
    have e1 : ∑' l, a l = ∑' i : LabIdx R, a i.1 := by
      refine (tsum_subtype_eq_of_support_subset (s := {l : Finset LatticeSite × ℕ | BulkShape R l.1 l.2 ∧
        ∀ g : Fin 8, l.1.image (squareSym g) = l.1}) fun l hl => ?_).symm
      have h1 : F.bulk l.1 l.2 ≠ 0 := fun h0 => hl (by simp only [a, h0, Pi.zero_apply, ite_self])
      exact ⟨hF.bulk_shape _ _ h1, hsq _ _ h1⟩
    have sa : Summable fun i : LabIdx R => a i.1 := by
      refine Summable.of_norm_bounded hNsm fun i => ?_
      rw [Real.norm_eq_abs]
      simp only [a]
      split_ifs with h1
      · exact (hN8 i.1.1 i.1.2).abs_le (small_of_good ht h1.2)
      · rw [abs_zero]; exact hN0 _
    have sv : Summable fun i : LabIdx R => if sh (some n) i then v i else 0 := by
      refine Summable.of_norm_bounded hNsm fun i => ?_
      rw [Real.norm_eq_abs]
      split_ifs
      · exact hv i
      · rw [abs_zero]; exact hN0 _
    change ∑' i, g (some n) i q = ∑' l, a l - _ - _
    rw [e1, ← tsum_mul_right, ← sa.tsum_sub sv, ← (sa.sub sv).tsum_sub (hhsm.mul_right _)]
    refine tsum_congr fun i => ?_
    simp only [g, a, hshort]
    by_cases h1 : IsShort n R i.1.2 <;> simp [h1]

end Extract

end PCMMassGap
