-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeExtractPair30B
import Mathlib

/-!
# Section 3, the vacuum part: the kinetic energy of distant pairs

The retained energy is a sum over anchors and pairs of sites. A pair is near if both sites lie in the ball of
radius `R`. The other pairs give local terms whose total norm is `exp(-c R)`, with `c` independent of `L`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical Extract

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-- Both sites of the pair lie in the ball of radius `R`. -/
def nearPair (R : ℕ) (p : LatticeSite × LatticeSite) : Prop := p.1 ∈ latticeBall R ∧ p.2 ∈ latticeBall R

/-- Majorant of the coefficient of a distant pair. -/
noncomputable def farMaj {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h R : ℕ)
    (p : LatticeSite × LatticeSite) : ℝ := if nearPair R p then 0 else kinMaj fam h p

lemma farMaj_nonneg {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h R : ℕ)
    (p : LatticeSite × LatticeSite) : 0 ≤ farMaj fam h R p := by
  unfold farMaj; split_ifs
  · exact le_rfl
  · exact kinMaj_nonneg fam h p

/-- The weighted sum over the distant pairs is exponentially small in `R`. -/
theorem exists_far_sum {m C : ℝ} (hm : 0 < m) {A : ℝ} (hA : 0 ≤ A) : ∃ (W : ℝ) (R₁ : ℕ), 1 ≤ W ∧
    ∀ {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L), fam.m_op = m → fam.C_M = C →
    ∀ (h R : ℕ), R₁ ≤ R → 1 ≤ R → ∀ S : Finset (LatticeSite × LatticeSite),
      ∑ p ∈ S, Real.exp (A * pairLoad R p) * (farMaj fam h R p * pairWt p) ≤ W * Real.exp (-(m / 8 * R)) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_pow_le_exp 64 (by positivity : 0 < m / 4)
  set c : ℝ := Real.exp (A * 35) * (C₁ * Real.exp (m / 4)) ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨1 + c * (auxBound m C * auxBound m C + Real.exp m * Real.exp m), ⌈4 * A / m⌉₊,
    le_add_of_nonneg_right (mul_nonneg hc0 (add_nonneg (mul_self_nonneg _) (by positivity))),
    fun {L} fam hfm hfC h R hR1 hR S => ?_⟩
  subst hfm; subst hfC
  set m := fam.m_op with hmdef
  let E : LatticeSite → ℝ := fun y => Real.exp (m * latNorm y)
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hAR : A / R ≤ m / 4 := by
    have h2 : 4 * A / m ≤ R := (Nat.le_ceil _).trans (by exact_mod_cast hR1)
    rw [div_le_iff₀ hm] at h2
    rw [div_le_iff₀ hRpos]; linarith
  set δ := Real.exp (-(m / 8 * R)) with hδ
  -- one distant pair
  have hone : ∀ p : LatticeSite × LatticeSite, ¬nearPair R p →
      Real.exp (A * pairLoad R p) * pairWt p ≤ c * δ * (E p.1 * E p.2) := fun p hp => by
    have n1 := latNorm_nonneg p.1
    have n2 := latNorm_nonneg p.2
    have hfar : (R : ℝ) ≤ latNorm p.1 + latNorm p.2 := by
      by_contra hlt
      push Not at hlt
      refine hp ⟨(mem_ball _ _).mpr ?_, (mem_ball _ _).mpr ?_⟩
      · have : (len p.1 : ℝ) ≤ R := by rw [← latNorm_eq_len]; linarith
        exact_mod_cast this
      · have : (len p.2 : ℝ) ≤ R := by rw [← latNorm_eq_len]; linarith
        exact_mod_cast this
    have hs : ∀ y : LatticeSite, (1 + latNorm y) ^ 64 ≤ C₁ * Real.exp (m / 4) * Real.exp (m / 4 * latNorm y) := fun y => by
      refine (h1 _ (by linarith [latNorm_nonneg y])).trans (le_of_eq ?_)
      rw [mul_assoc, ← Real.exp_add]; ring_nf
    have hl : A * (pairLoad R p : ℝ) ≤ A * 35 + (m / 4 * latNorm p.1 + m / 4 * latNorm p.2) := by
      have e : ∀ y : LatticeSite, A * ((len y / R : ℕ) : ℝ) ≤ m / 4 * latNorm y := fun y => by
        have h2 : ((len y / R : ℕ) : ℝ) ≤ latNorm y / R := by rw [latNorm_eq_len]; exact Nat.cast_div_le
        calc A * ((len y / R : ℕ) : ℝ) ≤ A * (latNorm y / R) := by gcongr
          _ = A / R * latNorm y := by ring
          _ ≤ m / 4 * latNorm y := mul_le_mul_of_nonneg_right hAR (latNorm_nonneg y)
      unfold pairLoad; push_cast
      have := e p.1; have := e p.2
      linarith
    calc Real.exp (A * pairLoad R p) * pairWt p
        ≤ Real.exp (A * 35 + (m / 4 * latNorm p.1 + m / 4 * latNorm p.2)) *
          ((C₁ * Real.exp (m / 4) * Real.exp (m / 4 * latNorm p.1)) *
            (C₁ * Real.exp (m / 4) * Real.exp (m / 4 * latNorm p.2))) := by
          refine mul_le_mul (Real.exp_le_exp.mpr hl) ?_ (zero_le_one.trans (one_le_pairWt p)) (Real.exp_pos _).le
          unfold pairWt
          exact mul_le_mul (hs _) (hs _) (by positivity) (by positivity)
      _ = c * Real.exp (m / 2 * latNorm p.1 + m / 2 * latNorm p.2) := by
          have e1 : Real.exp (m / 2 * latNorm p.1 + m / 2 * latNorm p.2) =
              Real.exp (m / 4 * latNorm p.1 + m / 4 * latNorm p.2) *
                (Real.exp (m / 4 * latNorm p.1) * Real.exp (m / 4 * latNorm p.2)) := by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf
          rw [e1, Real.exp_add, hc]; ring
      _ ≤ c * (δ * (E p.1 * E p.2)) := by
          refine mul_le_mul_of_nonneg_left ?_ hc0
          rw [hδ, ← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          nlinarith [mul_le_mul_of_nonneg_left hfar hm.le]
      _ = _ := by ring
  have hsum : ∑ p ∈ S, kinMaj fam h p * (E p.1 * E p.2) ≤
      auxBound m fam.C_M * auxBound m fam.C_M + Real.exp m * Real.exp m := by
    have h2 : ∀ p : LatticeSite × LatticeSite, kinMaj fam h p * (E p.1 * E p.2) =
        (1 / 2 : ℝ) * ∑ j : Fin 2, (|auxKer fam h j p.1| * E p.1) * (|auxKer fam h j p.2| * E p.2) +
          if p = (ax 0, ax 0) then Real.exp m * Real.exp m else 0 := fun p => by
      unfold kinMaj
      rw [add_mul, mul_assoc, Finset.sum_mul]
      congr 1
      · congr 1; exact Finset.sum_congr rfl fun j _ => by ring
      · split_ifs with hp
        · rw [hp]; simp only [E, latNorm_eq_len, len_ax]; simp
        · rw [zero_mul]
    simp only [h2]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    refine add_le_add ?_ ?_
    · have h3 : ∀ j : Fin 2, ∑ p ∈ S, (|auxKer fam h j p.1| * E p.1) * (|auxKer fam h j p.2| * E p.2) ≤
          auxBound m fam.C_M * auxBound m fam.C_M := fun j =>
        sum_pair_le (f := fun y => |auxKer fam h j y| * E y) (fun y => by positivity) (auxKer_mom fam h j) S
      have h4 := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 2))) => h3 j
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
      push_cast at h4
      linarith
    · rw [Finset.sum_ite_eq' S (ax 0, ax 0)]
      split_ifs
      · exact le_rfl
      · positivity
  calc ∑ p ∈ S, Real.exp (A * pairLoad R p) * (farMaj fam h R p * pairWt p)
      ≤ ∑ p ∈ S, c * δ * (kinMaj fam h p * (E p.1 * E p.2)) := by
        refine Finset.sum_le_sum fun p _ => ?_
        unfold farMaj
        have hK := kinMaj_nonneg fam h p
        split_ifs with hp
        · rw [zero_mul, mul_zero]; positivity
        · calc _ = kinMaj fam h p * (Real.exp (A * pairLoad R p) * pairWt p) := by ring
            _ ≤ kinMaj fam h p * (c * δ * (E p.1 * E p.2)) := mul_le_mul_of_nonneg_left (hone p hp) hK
            _ = _ := by ring
    _ ≤ c * δ * (auxBound m fam.C_M * auxBound m fam.C_M + Real.exp m * Real.exp m) := by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ _ := by
        have : 0 ≤ δ := (Real.exp_pos _).le
        nlinarith

/-- Terms from the distant pairs. -/
theorem exists_farTerms (hT : IsLieFrame M T) {m CM : ℝ} (hm : 0 < m) {A : ℝ} (hA : 0 ≤ A) :
    ∃ (C : ℝ) (R₁ : ℕ), 1 ≤ C ∧ ∀ {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L),
      fam.m_op = m → fam.C_M = CM → ∀ (d0 t : ℝ), 0 ≤ d0 → d0 ≤ 1 → 0 < t → t ≤ 1 → ∀ R : ℕ, R₁ ≤ R → 1 ≤ R →
      ∀ (h : ℕ) (lam : ℝ),
      ∃ 𝒯 : Terms M T t R A (C * |lam| * Real.exp (-(m / 8 * R))) A (C * |lam| * Real.exp (-(m / 8 * R)))
          (LatticeSite × LatticeSite),
        ∀ k p q, 𝒯.g k p q = if nearPair R p then 0 else
          -lam * (pairEnergy fam M h R d0 t p q - kinCoeff fam h p * dot p * maskS M T t q) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_c8_packet hT (unitMat M.repDim)
  obtain ⟨C₂, hC₂, h2⟩ := pairOne_le (M := M)
  obtain ⟨C₃, hC₃, h3⟩ := exists_compS_le T
  obtain ⟨W, R₁, hW, hsum⟩ := exists_far_sum (C := CM) hm hA
  have hc : 0 ≤ C₁ + C₂ + C₃ := by linarith
  refine ⟨(C₁ + C₂ + C₃) * W, R₁, one_le_mul_of_one_le_of_one_le (by linarith) hW,
    fun {L} fam hfm hfC d0 t hd0 hd1 ht ht1 R hR1 hR h lam => ?_⟩
  have hsumA := hsum fam hfm hfC h R hR1 hR
  set δ := Real.exp (-(m / 8 * R)) with hδ
  have hδ0 : 0 < δ := Real.exp_pos _
  let f : (LatticeSite × LatticeSite) → (LatticeSite → M.G) → ℝ := fun p q =>
    if nearPair R p then 0 else -lam * (kinCoeff fam h p * packet T (unitMat M.repDim) p q)
  let g : (LatticeSite × LatticeSite) → (LatticeSite → M.G) → ℝ := fun p q =>
    if nearPair R p then 0 else -lam * (pairEnergy fam M h R d0 t p q - kinCoeff fam h p * dot p * maskS M T t q)
  have hb : ∀ p, latticeBall 1 ⊆ pairSupp R p := fun p => (ball_mono (by omega)).trans (ball_subset_pairSupp R p)
  have hturn : ∀ (p : LatticeSite × LatticeSite) (s : Fin 8) {q q' : LatticeSite → M.G},
      (∀ x ∈ pairSupp R p, q x = q' x) → ∀ x ∈ pairSupp R p, q (squareSym s x) = q' (squareSym s x) :=
    fun p s q q' hq x hx => hq _ (by rw [← pairSupp_image R p s]; exact Finset.mem_image_of_mem _ hx)
  have hK0 : ∀ p, 0 ≤ kinMaj fam h p := kinMaj_nonneg fam h
  have hF0 : ∀ p, 0 ≤ farMaj fam h R p := farMaj_nonneg fam h R
  have hP0 : ∀ p : LatticeSite × LatticeSite, 0 ≤ pairWt p := fun p => zero_le_one.trans (one_le_pairWt p)
  have hpath : ∀ (p : LatticeSite × LatticeSite) (s : Fin 8), Reach (pairSupp R p) (squareSym s p.1) ∧
      Reach (pairSupp R p) (squareSym s p.2) := fun p s =>
    ⟨⟨s, p.1, rfl, (path_sym_subset R p s).1⟩, ⟨s, p.2, rfl, (path_sym_subset R p s).2⟩⟩
  have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht.le ht1
  have hgb : ∀ p q, |g p q| ≤ |lam| * ((C₂ + C₃) * (farMaj fam h R p * pairWt p)) := fun p q => by
    simp only [g, farMaj]
    split_ifs with hp
    · simp
    have e1 : |pairEnergy fam M h R d0 t p q| ≤ C₂ * kinMaj fam h p := by
      unfold pairEnergy
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
      have e2 := (Finset.abs_sum_le_sum_abs (fun s : Fin 8 => pairOne fam M h R d0 t p fun x => q (squareSym s x))
        Finset.univ).trans (Finset.sum_le_sum fun s _ => h2 fam h R d0 t hd0 hd1 ht ht1 p _)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e2
      push_cast at e2
      linarith
    have e3 : |kinCoeff fam h p * dot p * maskS M T t q| ≤ kinMaj fam h p * pairWt p * C₃ := by
      rw [abs_mul, abs_mul]
      refine mul_le_mul (mul_le_mul (abs_kinCoeff_le fam h p) (abs_dot_le_pairWt p) (abs_nonneg _) (hK0 p)) ?_
        (abs_nonneg _) (mul_nonneg (hK0 p) (hP0 p))
      unfold maskS; split_ifs
      · exact h3 q
      · rw [abs_zero]; exact hC₃
    have e4 : C₂ * kinMaj fam h p ≤ C₂ * (kinMaj fam h p * pairWt p) := by
      gcongr; exact le_mul_of_one_le_right (hK0 p) (one_le_pairWt p)
    rw [abs_mul, abs_neg]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
    linarith
  have hsum' : ∀ (S : Finset (LatticeSite × LatticeSite)) (k : ℝ), 0 ≤ k → k ≤ C₁ + C₂ + C₃ →
      ∑ p ∈ S, Real.exp (A * pairLoad R p) * (|lam| * (k * (farMaj fam h R p * pairWt p))) ≤
        (C₁ + C₂ + C₃) * W * |lam| * δ := fun S k hk0 hk => by
    calc _ = |lam| * k * ∑ p ∈ S, Real.exp (A * pairLoad R p) * (farMaj fam h R p * pairWt p) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
      _ ≤ |lam| * (C₁ + C₂ + C₃) * (W * δ) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hk (abs_nonneg _)) (hsumA S) ?_ (by positivity)
          exact Finset.sum_nonneg fun p _ => mul_nonneg (Real.exp_pos _).le (mul_nonneg (hF0 p) (hP0 p))
      _ = _ := by ring
  let 𝒯 : Terms M T t R A ((C₁ + C₂ + C₃) * W * |lam| * δ) A ((C₁ + C₂ + C₃) * W * |lam| * δ)
      (LatticeSite × LatticeSite) :=
    { supp := pairSupp R
      load := pairLoad R
      f := fun _ => f
      g := fun _ => g
      N := fun p => |lam| * (C₁ * (farMaj fam h R p * pairWt p))
      K := fun p => |lam| * ((C₂ + C₃) * (farMaj fam h R p * pairWt p))
      shape := pairSupp_shape hR
      fin := fun X s => (pairSupp_finite R X).subset fun p hp => hp.1
      sq := pairSupp_image R
      short := fun _ _ _ => ⟨rfl, rfl⟩
      f_local := fun _ p q q' hq => by
        simp only [f]
        split_ifs
        · rfl
        rw [packet_unit, packet_unit, compS_local T fun x hx => hq x (hb p hx)]
        congr 4
        exact Finset.sum_congr rfl fun s _ => ip_local (ball_subset_pairSupp R p (zero_mem_ball _))
          (sym_mem_pairSupp R p 0).1 (sym_mem_pairSupp R p 0).2 (hturn p s hq)
      g_local := fun _ p q q' hq => by
        simp only [g, pairEnergy]
        split_ifs
        · rfl
        rw [maskS_local fun x hx => hq x (hb p hx)]
        congr 3
        exact Finset.sum_congr rfl fun s _ => pairOne_local fam hR h d0 t p (ball_subset_pairSupp R p)
          (sym_mem_pairSupp R p 0).1 (sym_mem_pairSupp R p 0).2 (hturn p s hq)
      f_meas := fun _ p => by
        simp only [f, packet_unit]
        split_ifs
        · exact measurable_const
        exact measurable_const.mul (measurable_const.mul ((measurable_const.mul (Finset.measurable_sum _ fun s _ =>
          (ip_meas p).comp (measurable_turn s))).sub (measurable_const.mul (measurable_compS T))))
      g_meas := fun _ p => by
        simp only [g]
        split_ifs
        · exact measurable_const
        exact measurable_const.mul ((measurable_const.mul (Finset.measurable_sum _ fun s _ =>
          (pairOne_meas fam h R d0 t p).comp (measurable_turn s))).sub (measurable_const.mul (measurable_maskS t)))
      f_spin := fun _ p u v q => by simp only [f, packet_unit_spin hT]
      g_spin := fun _ p u v q => by
        simp only [g, pairEnergy, maskS_spin hT]
        split_ifs
        · rfl
        congr 3
        exact Finset.sum_congr rfl fun s _ => pairOne_spin fam h R d0 t p u v fun x => q (squareSym s x)
      f_sym := fun _ p s q => by simp only [f, packet_unit_sym]
      g_sym := fun _ p s q => by
        simp only [g, pairEnergy, maskS_sym]
        split_ifs
        · rfl
        congr 3
        exact sum_turn s fun φ => pairOne fam M h R d0 t p fun x => q (φ x)
      N_nonneg := fun p => by have := hF0 p; have := hP0 p; positivity
      f_bound := fun _ p => by
        simp only [f, farMaj]
        split_ifs with hp
        · exact C8Bound.zero (by simp)
        have e1 := ((h1 t ht ht1 p (pairSupp R p) (hb p) (hpath p)).const_mul (kinCoeff fam h p)).const_mul (-lam)
        refine e1.weaken subset_rfl ?_
        rw [abs_neg]
        have e2 := abs_kinCoeff_le fam h p
        have e3 := hP0 p
        have e4 := hK0 p
        calc |lam| * (|kinCoeff fam h p| * (C₁ * t ^ 2 * pairWt p)) ≤
            |lam| * (kinMaj fam h p * (C₁ * 1 * pairWt p)) := by gcongr
          _ = _ := by ring
      N_sum := fun S => hsum' S C₁ (by linarith) (by linarith)
      g_le := fun _ => hgb
      K_sum := fun S => by
        have e1 := hsum' S (C₁ + C₂ + C₃) hc le_rfl
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_)) e1
        ring
      g_eq := fun _ p q hq => by
        have e1 : ∀ s : Fin 8, GoodOn M t (latticeBall (8 * R)) fun x => q (squareSym s x) := fun s =>
          (goodOn_sym s (ball_image_sym _ s) q).mpr fun e h1 h2 =>
            hq e (ball_subset_pairSupp R p h1) (ball_subset_pairSupp R p h2)
        have e2 : GoodOn M t (latticeBall 1) q := fun e h1 h2 => hq e (hb p h1) (hb p h2)
        simp only [f, g, pairEnergy, packet_unit, maskS, ite_eq_left e2]
        split_ifs
        · rfl
        rw [Finset.sum_congr rfl fun s _ => pairOne_good fam hR h d0 ht p (e1 s), ← Finset.mul_sum]
        ring
      f_one := fun p => by
        have e1 : ∀ s : Fin 8, ip M p (fun x => (fun _ => (1 : M.G)) (squareSym s x)) = 0 := fun s => by
          rw [ip_eq]; simp [frobInner]
        simp only [f, packet_unit, compS_const]
        split_ifs
        · rfl
        rw [Finset.sum_eq_zero fun s _ => e1 s]; ring
      f_aff := fun p A₁ A₂ => by
        simp only [f]
        split_ifs
        · exact AffHess.const (T := T) (A₁ := A₁) (A₂ := A₂) 0
        have e1 := ((affHess_packet (A₁ := A₁) (A₂ := A₂) hT (unitMat M.repDim) (unit_basis_lie hT) p).const_mul
          (kinCoeff fam h p)).const_mul (-lam)
        exact e1.congr (by ring) }
  exact ⟨𝒯, fun k p q => rfl⟩

end PCMMassGap
