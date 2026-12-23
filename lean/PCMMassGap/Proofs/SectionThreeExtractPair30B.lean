-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeExtractKin30B
public import PCMMassGap.Proofs.SectionThreeExtractList30B
import Mathlib

/-!
# Section 3, extraction: the energy minus the compensators

`[SharpO4, (5.41)]`. The difference `E - ∑_o S_o` is a sum of local terms, one for each pair of sites `(y, z)`.
With all bonds good the term is the coefficient of the pair times a compensated packet, so it has zero affine
Hessian and size `C t²`. The constant depends on the moments of `ℓ_h` only, not on `L`.
-/

@[expose] public section

namespace PCMMassGap

namespace Extract

open scoped BigOperators Matrix
open Classical

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-! ### 1. The scalar products -/

lemma ip_sym (p : LatticeSite × LatticeSite) (g : Fin 8) (q : LatticeSite → M.G) :
    ip M p (fun x => q (squareSym g x)) =
      ∑ k, rel M (unitMat M.repDim k) (squareSym g p.1) q * rel M (unitMat M.repDim k) (squareSym g p.2) q := by
  unfold ip; simp only [rel_sym]

lemma ip_eq (p : LatticeSite × LatticeSite) (q : LatticeSite → M.G) :
    ip M p q = frobInner (M.ρ (q p.1) * (M.ρ (q (0, 0)))ᴴ - 1) (M.ρ (q p.2) * (M.ρ (q (0, 0)))ᴴ - 1) :=
  unit_basis _ _

lemma ip_spin (p : LatticeSite × LatticeSite) (u v : M.G) (q : LatticeSite → M.G) :
    ip M p (fun x => u * q x * v) = ip M p q := by
  rw [ip_eq, ip_eq, relMat_spin, relMat_spin, frobInner_conj]
  congr 1
  have h1 := M.ρ_unitary u
  generalize M.ρ (q p.1) * (M.ρ (q (0, 0)))ᴴ - 1 = X
  calc (M.ρ u)ᴴ * (M.ρ u * X * (M.ρ u)ᴴ) * M.ρ u = ((M.ρ u)ᴴ * M.ρ u) * X * ((M.ρ u)ᴴ * M.ρ u) := by
        simp only [mul_assoc]
    _ = X := by rw [h1, one_mul, mul_one]

lemma ip_local {X : Finset LatticeSite} {p : LatticeSite × LatticeSite} (h0 : ((0, 0) : LatticeSite) ∈ X)
    (h1 : p.1 ∈ X) (h2 : p.2 ∈ X) {q q' : LatticeSite → M.G} (h : ∀ x ∈ X, q x = q' x) : ip M p q = ip M p q' := by
  unfold ip rel; rw [h _ h0, h _ h1, h _ h2]

lemma ip_meas (p : LatticeSite × LatticeSite) : Measurable (ip M p) := by
  unfold ip
  exact Finset.measurable_sum _ fun k _ => (measurable_relCoord' p.1 _).mul (measurable_relCoord' p.2 _)
where
  measurable_relCoord' (x : LatticeSite) (B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : Measurable (rel M B x) :=
    measurable_relCoord (fun _ => 0) x B

lemma chord_sq (x : LatticeSite) (q : LatticeSite → M.G) : M.chordDist (q x) (q (0, 0)) ^ 2 = ip M (x, x) q := by
  rw [ip_eq]
  have h3 := chordDist_mul_right M (q x) (q (0, 0)) (q (0, 0))⁻¹
  rw [mul_inv_cancel] at h3
  rw [← h3, rho_rel, chordDist_sq_def, map_one]
  rfl

lemma packet_unit (p : LatticeSite × LatticeSite) (q : LatticeSite → M.G) :
    packet T (unitMat M.repDim) p q =
      (1 / 8 : ℝ) * ∑ g : Fin 8, ip M p (fun x => q (squareSym g x)) - dot p * compS M T q := by
  simp only [ip_sym]; rfl

lemma packet_unit_spin (hT : IsLieFrame M T) (p : LatticeSite × LatticeSite) (u v : M.G) (q : LatticeSite → M.G) :
    packet T (unitMat M.repDim) p (fun x => u * q x * v) = packet T (unitMat M.repDim) p q := by
  rw [packet_unit, packet_unit, compS_spin hT]
  congr 2
  exact Finset.sum_congr rfl fun g _ => ip_spin p u v fun x => q (squareSym g x)

lemma packet_unit_sym (p : LatticeSite × LatticeSite) (s : Fin 8) (q : LatticeSite → M.G) :
    packet T (unitMat M.repDim) p (fun x => q (squareSym s x)) = packet T (unitMat M.repDim) p q := by
  rw [packet_unit, packet_unit, compS_sym]
  congr 2
  exact sum_turn s fun f => ip M p fun x => q (f x)

lemma measurable_turn (g : Fin 8) : Measurable fun (q : LatticeSite → M.G) x => q (squareSym g x) :=
  measurable_pi_iff.mpr fun x => measurable_pi_apply (squareSym g x)

/-! ### 2. The energy of a pair -/

section

variable {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)

lemma dirS_meas (c0 d0 t : ℝ) : Measurable (dirS M c0 d0 t) := by
  unfold dirS
  have h : Measurable fun q : LatticeSite → M.G => M.chordDist (q (ax 0)) (q (0, 0)) := measurable_chord _ _
  exact measurable_const.mul (Measurable.ite (measurableSet_le h measurable_const)
    (measurable_const.mul (h.pow_const 2)) (measurable_const.mul h))

lemma dirS_spin (c0 d0 t : ℝ) (u v : M.G) (q : LatticeSite → M.G) :
    dirS M c0 d0 t (fun x => u * q x * v) = dirS M c0 d0 t q := by
  unfold dirS; simp only [chordDist_mul_right, chordDist_mul_left]

lemma ax_mem_ball {R : ℕ} (hR : 1 ≤ R) (j : Fin 2) : ax j ∈ latticeBall (8 * R) := by
  rw [mem_ball, len_ax]; omega

lemma pairOne_local {R : ℕ} (hR : 1 ≤ R) (h : ℕ) (d0 t : ℝ) (p : LatticeSite × LatticeSite) {X : Finset LatticeSite}
    (hX : latticeBall (8 * R) ⊆ X) (h1 : p.1 ∈ X) (h2 : p.2 ∈ X) {q q' : LatticeSite → M.G}
    (hq : ∀ x ∈ X, q x = q' x) : pairOne fam M h R d0 t p q = pairOne fam M h R d0 t p q' := by
  unfold pairOne dirS
  rw [ip_local (hX (zero_mem_ball _)) h1 h2 hq, hq _ (hX (ax_mem_ball hR 0)), hq _ (hX (zero_mem_ball _))]
  simp only [lmask_local _ fun x hx => hq x (hX hx)]

lemma pairOne_meas (h R : ℕ) (d0 t : ℝ) (p : LatticeSite × LatticeSite) :
    Measurable (pairOne fam M h R d0 t p) := by
  unfold pairOne
  refine (measurable_const.mul (Finset.measurable_sum _ fun j _ => measurable_const.mul
    (Measurable.ite (measurableSet_lmask _ _ _ _) (ip_meas p) measurable_const))).add ?_
  split_ifs
  · exact dirS_meas _ _ _
  · exact measurable_const

lemma pairOne_spin (h R : ℕ) (d0 t : ℝ) (p : LatticeSite × LatticeSite) (u v : M.G) (q : LatticeSite → M.G) :
    pairOne fam M h R d0 t p (fun x => u * q x * v) = pairOne fam M h R d0 t p q := by
  unfold pairOne; simp only [lmask_spin, ip_spin, dirS_spin]

/-- With all bonds good the energy of a pair is its coefficient times the scalar product. -/
lemma pairOne_good {R : ℕ} (hR : 1 ≤ R) (h : ℕ) (d0 : ℝ) {t : ℝ} (ht : 0 < t) (p : LatticeSite × LatticeSite)
    {q : LatticeSite → M.G} (hq : GoodOn M t (latticeBall (8 * R)) q) :
    pairOne fam M h R d0 t p q = kinCoeff fam h p * ip M p q := by
  have hRs : 0 < maskLen fam := by unfold maskLen; have := fam.hm_op; positivity
  unfold pairOne kinCoeff
  simp only [ite_eq_left (lmask_of_good ht.le hRs _ hq)]
  rw [add_mul, mul_assoc, Finset.sum_mul]
  congr 1
  split_ifs with hp
  · have h1 : M.chordDist (q (ax 0)) (q (0, 0)) ≤ t := by
      refine goodOn_iff.mp hq _ (ax_mem_ball hR 0) _ (zero_mem_ball _) ?_
      simp [ax, unitAxisStep]
    unfold dirS
    rw [ite_eq_left h1, chord_sq, hp]; ring
  · rw [zero_mul]

lemma pairOne_le : ∃ C : ℝ, 1 ≤ C ∧ ∀ {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h R : ℕ)
    (d0 t : ℝ), 0 ≤ d0 → d0 ≤ 1 → 0 < t → t ≤ 1 → ∀ (p : LatticeSite × LatticeSite) (q : LatticeSite → M.G),
      |pairOne fam M h R d0 t p q| ≤ C * kinMaj fam h p := by
  obtain ⟨C₁, hC₁, hip⟩ := ip_bound M
  set D : ℝ := 2 * Real.sqrt M.repDim with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨1 + C₁ + 2 * (D ^ 2 + D), by nlinarith [sq_nonneg D], fun {L} fam h R d0 t hd0 hd1 ht ht1 p q => ?_⟩
  have hdir : |dirS M fam.c0 d0 t q| ≤ 2 * (D ^ 2 + D) := by
    have h1 := chordDist_le_two_sqrt_repDim M (q (ax 0)) (q (0, 0))
    have h2 := chord_nonneg M (q (ax 0)) (q (0, 0))
    have h3 : M.chordDist (q (ax 0)) (q (0, 0)) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ h2 h1 2
    have h4 := fam.hc0
    have h5 := fam.hc0_le_one
    have h6 : d0 * t ≤ 1 := (mul_le_of_le_one_right hd0 ht1).trans hd1
    unfold dirS
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
      nlinarith [sq_nonneg (M.chordDist (q (ax 0)) (q (0, 0)))]
    · rw [abs_of_nonneg (by positivity)]
      nlinarith [sq_nonneg D, mul_nonneg hd0 ht.le]
  unfold pairOne kinMaj
  refine (abs_add_le _ _).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_left_comm, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)) (by norm_num)
    rw [abs_mul, abs_mul, mul_comm (1 + C₁ + _)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    split_ifs
    · linarith [hip p q, sq_nonneg D]
    · rw [abs_zero]; positivity
  · split_ifs
    · linarith
    · simp

end

/-! ### 3. Sums over the pairs -/

lemma sum_pair_le {f : LatticeSite → ℝ} (hf : ∀ y, 0 ≤ f y) {W : ℝ} (hW : ∀ S : Finset LatticeSite, ∑ y ∈ S, f y ≤ W)
    (S : Finset (LatticeSite × LatticeSite)) : ∑ p ∈ S, f p.1 * f p.2 ≤ W * W := by
  have hW0 : 0 ≤ W := by simpa using hW ∅
  calc ∑ p ∈ S, f p.1 * f p.2 ≤ ∑ p ∈ S.image Prod.fst ×ˢ S.image Prod.snd, f p.1 * f p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_product fun p _ _ => mul_nonneg (hf _) (hf _)
    _ = (∑ y ∈ S.image Prod.fst, f y) * ∑ y ∈ S.image Prod.snd, f y := by
        rw [Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ W * W := mul_le_mul (hW _) (hW _) (Finset.sum_nonneg fun y _ => hf y) hW0

/-- The weighted sum of the majorants is bounded by a constant that depends on the moments only. -/
theorem exists_maj_sum {m C : ℝ} (hm : 0 < m) {A : ℝ} (hA : 0 ≤ A) : ∃ (W : ℝ) (R₁ : ℕ), 1 ≤ W ∧
    ∀ {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L), fam.m_op = m → fam.C_M = C →
    ∀ (h R : ℕ), R₁ ≤ R → 1 ≤ R → ∀ S : Finset (LatticeSite × LatticeSite),
      ∑ p ∈ S, Real.exp (A * pairLoad R p) * (kinMaj fam h p * pairWt p) ≤ W := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_pow_le_exp 64 (by positivity : 0 < m / 2)
  set c : ℝ := Real.exp (A * 35) * (C₁ * Real.exp (m / 2)) ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨1 + c * (auxBound m C * auxBound m C + Real.exp m * Real.exp m), ⌈2 * A / m⌉₊,
    le_add_of_nonneg_right (mul_nonneg hc0 (add_nonneg (mul_self_nonneg _) (by positivity))),
    fun {L} fam hfm hfC h R hR1 hR S => ?_⟩
  subst hfm; subst hfC
  set m := fam.m_op with hmdef
  let E : LatticeSite → ℝ := fun y => Real.exp (m * latNorm y)
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hAR : A / R ≤ m / 2 := by
    have h2 : 2 * A / m ≤ R := (Nat.le_ceil _).trans (by exact_mod_cast hR1)
    rw [div_le_iff₀ hm] at h2
    rw [div_le_iff₀ hRpos]; linarith
  -- one pair
  have hone : ∀ p : LatticeSite × LatticeSite, Real.exp (A * pairLoad R p) * pairWt p ≤ c * (E p.1 * E p.2) := fun p => by
    have hs : ∀ y : LatticeSite, (1 + latNorm y) ^ 64 ≤ C₁ * Real.exp (m / 2) * Real.exp (m / 2 * latNorm y) := fun y => by
      refine (h1 _ (by linarith [latNorm_nonneg y])).trans (le_of_eq ?_)
      rw [mul_assoc, ← Real.exp_add]; ring_nf
    have hl : A * (pairLoad R p : ℝ) ≤ A * 35 + (m / 2 * latNorm p.1 + m / 2 * latNorm p.2) := by
      have e : ∀ y : LatticeSite, A * ((len y / R : ℕ) : ℝ) ≤ m / 2 * latNorm y := fun y => by
        have h2 : ((len y / R : ℕ) : ℝ) ≤ latNorm y / R := by rw [latNorm_eq_len]; exact Nat.cast_div_le
        calc A * ((len y / R : ℕ) : ℝ) ≤ A * (latNorm y / R) := by gcongr
          _ = A / R * latNorm y := by ring
          _ ≤ m / 2 * latNorm y := mul_le_mul_of_nonneg_right hAR (latNorm_nonneg y)
      unfold pairLoad; push_cast
      have := e p.1; have := e p.2
      linarith
    have hE : ∀ y : LatticeSite, Real.exp (m / 2 * latNorm y) * Real.exp (m / 2 * latNorm y) = E y := fun y => by
      rw [← Real.exp_add]; simp only [E]; ring_nf
    calc Real.exp (A * pairLoad R p) * pairWt p
        ≤ Real.exp (A * 35 + (m / 2 * latNorm p.1 + m / 2 * latNorm p.2)) *
          ((C₁ * Real.exp (m / 2) * Real.exp (m / 2 * latNorm p.1)) *
            (C₁ * Real.exp (m / 2) * Real.exp (m / 2 * latNorm p.2))) := by
          refine mul_le_mul (Real.exp_le_exp.mpr hl) ?_ (zero_le_one.trans (one_le_pairWt p)) (Real.exp_pos _).le
          unfold pairWt
          exact mul_le_mul (hs _) (hs _) (by have := latNorm_nonneg p.2; positivity) (by positivity)
      _ = c * ((Real.exp (m / 2 * latNorm p.1) * Real.exp (m / 2 * latNorm p.1)) *
          (Real.exp (m / 2 * latNorm p.2) * Real.exp (m / 2 * latNorm p.2))) := by
          rw [Real.exp_add, Real.exp_add, hc]; ring
      _ = c * (E p.1 * E p.2) := by rw [hE, hE]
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
  calc ∑ p ∈ S, Real.exp (A * pairLoad R p) * (kinMaj fam h p * pairWt p)
      ≤ ∑ p ∈ S, c * (kinMaj fam h p * (E p.1 * E p.2)) := by
        refine Finset.sum_le_sum fun p _ => ?_
        calc _ = kinMaj fam h p * (Real.exp (A * pairLoad R p) * pairWt p) := by ring
          _ ≤ kinMaj fam h p * (c * (E p.1 * E p.2)) := mul_le_mul_of_nonneg_left (hone p) (kinMaj_nonneg fam h p)
          _ = _ := by ring
    _ ≤ c * (auxBound m fam.C_M * auxBound m fam.C_M + Real.exp m * Real.exp m) := by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum hc0
    _ ≤ _ := le_add_of_nonneg_left zero_le_one

/-! ### 4. The terms -/

/-- Terms from the energy. -/
theorem exists_pairTerms (hT : IsLieFrame M T) {m CM : ℝ} (hm : 0 < m) {A A' : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A') :
    ∃ (C : ℝ) (R₁ : ℕ), 1 ≤ C ∧ ∀ {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L), 6 ≤ L →
      fam.m_op = m → fam.C_M = CM → ∀ (d0 t : ℝ), 0 ≤ d0 → d0 ≤ 1 → 0 < t → t ≤ 1 → ∀ R : ℕ, R₁ ≤ R → 1 ≤ R →
      2 * Real.sqrt M.repDim ≤ t * Real.exp ((8 * R - 3 : ℝ) / maskLen fam) → ∀ (h : ℕ) (lam : ℝ),
      ∃ 𝒯 : Terms M T t R A (C * |lam| * t ^ 2) A' (C * |lam|) (LatticeSite × LatticeSite),
        ∀ (n : ℕ) [NeZero n] (V : TorusConfig M n), ∑ o, ∑' p, 𝒯.g (some n) p (anchoredCfg V o) =
          -lam * (kinEnergy fam d0 h n t V - ∑ o, maskS M T t (anchoredCfg V o)) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_c8_packet hT (unitMat M.repDim)
  obtain ⟨C₂, hC₂, h2⟩ := pairOne_le (M := M)
  obtain ⟨C₃, hC₃, h3⟩ := exists_compS_le T
  obtain ⟨W, R₁, hW, hsum⟩ := exists_maj_sum (C := CM) hm hA
  obtain ⟨W', R₁', hW', hsum'⟩ := exists_maj_sum (C := CM) hm hA'
  have hc : 0 ≤ C₁ + C₂ + C₃ := by linarith
  refine ⟨C₁ * W + (C₁ + C₂ + C₃) * W', max R₁ R₁', le_add_of_le_of_nonneg (one_le_mul_of_one_le_of_one_le hC₁ hW)
    (by positivity), fun {L} fam hL hfm hfC d0 t hd0 hd1 ht ht1 R hR1 hR hD h lam => ?_⟩
  have hsumA := hsum fam hfm hfC h R ((le_max_left _ _).trans hR1) hR
  have hsumA' := hsum' fam hfm hfC h R ((le_max_right _ _).trans hR1) hR
  let f : (LatticeSite × LatticeSite) → (LatticeSite → M.G) → ℝ := fun p q =>
    -lam * (kinCoeff fam h p * packet T (unitMat M.repDim) p q)
  let g : (LatticeSite × LatticeSite) → (LatticeSite → M.G) → ℝ := fun p q =>
    -lam * (pairEnergy fam M h R d0 t p q - kinCoeff fam h p * dot p * maskS M T t q)
  have hb : ∀ p, latticeBall 1 ⊆ pairSupp R p := fun p => (ball_mono (by omega)).trans (ball_subset_pairSupp R p)
  have hturn : ∀ (p : LatticeSite × LatticeSite) (s : Fin 8) {q q' : LatticeSite → M.G},
      (∀ x ∈ pairSupp R p, q x = q' x) → ∀ x ∈ pairSupp R p, q (squareSym s x) = q' (squareSym s x) :=
    fun p s q q' hq x hx => hq _ (by rw [← pairSupp_image R p s]; exact Finset.mem_image_of_mem _ hx)
  have hK0 : ∀ p, 0 ≤ kinMaj fam h p := kinMaj_nonneg fam h
  have hP0 : ∀ p : LatticeSite × LatticeSite, 0 ≤ pairWt p := fun p => zero_le_one.trans (one_le_pairWt p)
  have hpath : ∀ (p : LatticeSite × LatticeSite) (s : Fin 8), Reach (pairSupp R p) (squareSym s p.1) ∧
      Reach (pairSupp R p) (squareSym s p.2) := fun p s =>
    ⟨⟨s, p.1, rfl, (path_sym_subset R p s).1⟩, ⟨s, p.2, rfl, (path_sym_subset R p s).2⟩⟩
  have hgb : ∀ p q, |g p q| ≤ |lam| * ((C₂ + C₃) * (kinMaj fam h p * pairWt p)) := fun p q => by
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
    simp only [g]
    rw [abs_mul, abs_neg]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
    linarith
  let 𝒯 : Terms M T t R A ((C₁ * W + (C₁ + C₂ + C₃) * W') * |lam| * t ^ 2) A'
      ((C₁ * W + (C₁ + C₂ + C₃) * W') * |lam|) (LatticeSite × LatticeSite) :=
    { supp := pairSupp R
      load := pairLoad R
      f := fun _ => f
      g := fun _ => g
      N := fun p => |lam| * (C₁ * t ^ 2 * (kinMaj fam h p * pairWt p))
      K := fun p => |lam| * ((C₂ + C₃) * (kinMaj fam h p * pairWt p))
      shape := pairSupp_shape hR
      fin := fun X s => (pairSupp_finite R X).subset fun p hp => hp.1
      sq := pairSupp_image R
      short := fun _ _ _ => ⟨rfl, rfl⟩
      f_local := fun _ p q q' hq => by
        simp only [f]
        rw [packet_unit, packet_unit, compS_local T fun x hx => hq x (hb p hx)]
        congr 4
        exact Finset.sum_congr rfl fun s _ => ip_local (ball_subset_pairSupp R p (zero_mem_ball _))
          (sym_mem_pairSupp R p 0).1 (sym_mem_pairSupp R p 0).2 (hturn p s hq)
      g_local := fun _ p q q' hq => by
        simp only [g, pairEnergy]
        rw [maskS_local fun x hx => hq x (hb p hx)]
        congr 3
        exact Finset.sum_congr rfl fun s _ => pairOne_local fam hR h d0 t p (ball_subset_pairSupp R p)
          (sym_mem_pairSupp R p 0).1 (sym_mem_pairSupp R p 0).2 (hturn p s hq)
      f_meas := fun _ p => by
        simp only [f, packet_unit]
        exact measurable_const.mul (measurable_const.mul ((measurable_const.mul (Finset.measurable_sum _ fun s _ =>
          (ip_meas p).comp (measurable_turn s))).sub (measurable_const.mul (measurable_compS T))))
      g_meas := fun _ p => measurable_const.mul ((measurable_const.mul (Finset.measurable_sum _ fun s _ =>
        (pairOne_meas fam h R d0 t p).comp (measurable_turn s))).sub (measurable_const.mul (measurable_maskS t)))
      f_spin := fun _ p u v q => by simp only [f, packet_unit_spin hT]
      g_spin := fun _ p u v q => by
        simp only [g, pairEnergy, maskS_spin hT]
        congr 3
        exact Finset.sum_congr rfl fun s _ => pairOne_spin fam h R d0 t p u v fun x => q (squareSym s x)
      f_sym := fun _ p s q => by simp only [f, packet_unit_sym]
      g_sym := fun _ p s q => by
        simp only [g, pairEnergy, maskS_sym]
        congr 3
        exact sum_turn s fun φ => pairOne fam M h R d0 t p fun x => q (φ x)
      N_nonneg := fun p => by have := hK0 p; have := hP0 p; positivity
      f_bound := fun _ p => by
        have e1 := ((h1 t ht ht1 p (pairSupp R p) (hb p) (hpath p)).const_mul (kinCoeff fam h p)).const_mul (-lam)
        refine e1.weaken subset_rfl ?_
        rw [abs_neg]
        have e2 := abs_kinCoeff_le fam h p
        have e3 := hP0 p
        calc |lam| * (|kinCoeff fam h p| * (C₁ * t ^ 2 * pairWt p)) ≤
            |lam| * (kinMaj fam h p * (C₁ * t ^ 2 * pairWt p)) := by gcongr
          _ = _ := by ring
      N_sum := fun S => by
        calc ∑ p ∈ S, Real.exp (A * pairLoad R p) * (|lam| * (C₁ * t ^ 2 * (kinMaj fam h p * pairWt p)))
            = |lam| * C₁ * t ^ 2 * ∑ p ∈ S, Real.exp (A * pairLoad R p) * (kinMaj fam h p * pairWt p) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
          _ ≤ |lam| * C₁ * t ^ 2 * W := by gcongr; exact hsumA S
          _ ≤ _ := by
              have : 0 ≤ (C₁ + C₂ + C₃) * W' * |lam| * t ^ 2 := by positivity
              linarith
      g_le := fun _ => hgb
      K_sum := fun S => by
        calc ∑ p ∈ S, Real.exp (A' * pairLoad R p) * (|lam| * ((C₂ + C₃) * (kinMaj fam h p * pairWt p)) +
              |lam| * (C₁ * t ^ 2 * (kinMaj fam h p * pairWt p)))
            ≤ ∑ p ∈ S, |lam| * (C₁ + C₂ + C₃) * (Real.exp (A' * pairLoad R p) * (kinMaj fam h p * pairWt p)) := by
              refine Finset.sum_le_sum fun p _ => ?_
              have e1 : t ^ 2 ≤ 1 := pow_le_one₀ ht.le ht1
              have e2 : 0 ≤ kinMaj fam h p * pairWt p := mul_nonneg (hK0 p) (hP0 p)
              have e3 : C₁ * t ^ 2 * (kinMaj fam h p * pairWt p) ≤ C₁ * (kinMaj fam h p * pairWt p) := by
                gcongr; exact mul_le_of_le_one_right (by linarith) e1
              calc _ ≤ Real.exp (A' * pairLoad R p) * (|lam| * ((C₂ + C₃) * (kinMaj fam h p * pairWt p)) +
                    |lam| * (C₁ * (kinMaj fam h p * pairWt p))) := by gcongr
                _ = _ := by ring
          _ ≤ |lam| * (C₁ + C₂ + C₃) * W' := by
              rw [← Finset.mul_sum]; gcongr; exact hsumA' S
          _ ≤ _ := by
              have : 0 ≤ C₁ * W * |lam| := by positivity
              linarith
      g_eq := fun _ p q hq => by
        have e1 : ∀ s : Fin 8, GoodOn M t (latticeBall (8 * R)) fun x => q (squareSym s x) := fun s =>
          (goodOn_sym s (ball_image_sym _ s) q).mpr fun e h1 h2 =>
            hq e (ball_subset_pairSupp R p h1) (ball_subset_pairSupp R p h2)
        have e2 : GoodOn M t (latticeBall 1) q := fun e h1 h2 => hq e (hb p h1) (hb p h2)
        simp only [f, g, pairEnergy, packet_unit, maskS, ite_eq_left e2]
        rw [Finset.sum_congr rfl fun s _ => pairOne_good fam hR h d0 ht p (e1 s), ← Finset.mul_sum]
        ring
      f_one := fun p => by
        have e1 : ∀ s : Fin 8, ip M p (fun x => (fun _ => (1 : M.G)) (squareSym s x)) = 0 := fun s => by
          rw [ip_eq]; simp [frobInner]
        simp only [f, packet_unit, compS_const]
        rw [Finset.sum_eq_zero fun s _ => e1 s]; ring
      f_aff := fun p A₁ A₂ => by
        have e1 := ((affHess_packet (A₁ := A₁) (A₂ := A₂) hT (unitMat M.repDim) (unit_basis_lie hT) p).const_mul
          (kinCoeff fam h p)).const_mul (-lam)
        exact e1.congr (by ring) }
  refine ⟨𝒯, fun n _ V => ?_⟩
  have hpt : ∀ o : TorusSite n, ∑' p, 𝒯.g (some n) p (anchoredCfg V o) =
      -lam * (∑' p, pairEnergy fam M h R d0 t p (anchoredCfg V o) - maskS M T t (anchoredCfg V o)) := fun o => by
    change ∑' p, g p (anchoredCfg V o) = _
    have s1 := (summable_pairEnergy fam (M := M) h R d0 t (anchoredCfg V o)).1
    have hdot : Summable fun p => kinCoeff fam h p * dot p := by
      by_contra hns
      have := tsum_kinCoeff_dot fam hL h
      rw [tsum_eq_zero_of_not_summable hns] at this
      exact zero_ne_one this
    simp only [g]
    rw [tsum_mul_left, s1.tsum_sub (hdot.mul_right _), tsum_mul_right, tsum_kinCoeff_dot fam hL h, one_mul]
  simp only [hpt]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, kinEnergy_eq_sum fam ht hD d0 h V]

end Extract

end PCMMassGap
