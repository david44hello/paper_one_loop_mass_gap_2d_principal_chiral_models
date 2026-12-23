-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeExtractLabel30B
import Mathlib

/-!
# Section 3, extraction: the lists at two couplings

The lists stop at path length `R`, so their difference at two couplings is one term with support in the
ball of radius `8 R`. It is small: the terms of degree three and more carry `t³`, the packets `t²`.
-/

@[expose] public section

namespace PCMMassGap

namespace Extract

open scoped BigOperators Matrix
open Classical

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-! ### 1. Weights -/

lemma exists_pow_le_exp (k : ℕ) {s : ℝ} (hs : 0 < s) : ∃ C : ℝ, 1 ≤ C ∧ ∀ u : ℝ, 0 ≤ u →
    u ^ k ≤ C * Real.exp (s * u) := by
  refine ⟨1 + (k.factorial : ℝ) / s ^ k, le_add_of_nonneg_right (by positivity), fun u hu => ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (s * u) (by positivity) k
  have h2 : u ^ k = (k.factorial : ℝ) / s ^ k * ((s * u) ^ k / k.factorial) := by
    rw [mul_pow]; field_simp
  rw [h2]
  have h3 : (0 : ℝ) ≤ (k.factorial : ℝ) / s ^ k := by positivity
  calc (k.factorial : ℝ) / s ^ k * ((s * u) ^ k / k.factorial)
      ≤ (k.factorial : ℝ) / s ^ k * Real.exp (s * u) := by gcongr
    _ ≤ (1 + (k.factorial : ℝ) / s ^ k) * Real.exp (s * u) := by gcongr; linarith

lemma le_pathParam {n : ℕ} (r : Fin n → LatticeSite) (i : Fin n) : 1 + latNorm (r i) ≤ pathParam r := by
  unfold pathParam
  have h := Finset.single_le_sum (f := fun i => latNorm (r i)) (fun i _ => latNorm_nonneg _) (Finset.mem_univ i)
  have h2 : ∑ i, latNorm (r i) = ∑ i, ((|(r i).1| + |(r i).2| : ℤ) : ℝ) := rfl
  linarith

lemma one_le_pathParam {n : ℕ} (r : Fin n → LatticeSite) : 1 ≤ pathParam r := by
  unfold pathParam
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => latNorm_nonneg (r i))

lemma exp_le_pathWeight (s : ℝ) {u : ℝ} (hu : 0 ≤ u) : Real.exp (s * u) ≤ pathWeight s u := by
  unfold pathWeight
  exact le_mul_of_one_le_right (Real.exp_pos _).le (one_le_pow₀ (by linarith))

lemma one_le_pathWeight {s u : ℝ} (hs : 0 < s) (hu : 0 ≤ u) : 1 ≤ pathWeight s u :=
  (Real.one_le_exp (by positivity)).trans (exp_le_pathWeight s hu)

/-- The path parameter of a pair. -/
noncomputable def pairPar (p : LatticeSite × LatticeSite) : ℝ :=
  1 + ((|p.1.1| + |p.1.2| + |p.2.1| + |p.2.2| : ℤ) : ℝ)

lemma pairPar_eq (p : LatticeSite × LatticeSite) : pairPar p = 1 + latNorm p.1 + latNorm p.2 := by
  unfold pairPar latNorm; push_cast; ring

lemma pathWeight_le_quad {s : ℝ} (p : LatticeSite × LatticeSite) :
    pathWeight s (pairPar p) ≤ quadPacketWeight s p := by
  unfold quadPacketWeight
  refine le_add_of_nonneg_right (mul_nonneg ?_ ?_)
  · positivity
  · unfold pathWeight; positivity

/-! ### 2. The finite form of the lists -/

/-- A mask that keeps only path lengths at most `R`, and tests bonds of the ball of radius `8 R`. -/
structure GoodMask (M : PCMGroupRep) (R : ℕ) (mask : (LatticeSite → M.G) → ℝ → Prop) : Prop where
  le : ∀ q u, mask q u → u ≤ R
  meas : ∀ u, MeasurableSet {q | mask q u}
  loc : ∀ u q q', (∀ x ∈ latticeBall (8 * R), q x = q' x) → (mask q u ↔ mask q' u)
  spin : ∀ u (a b : M.G) q, mask (fun x => a * q x * b) u ↔ mask q u
  sym : ∀ u (g : Fin 8) q, mask (fun x => q (squareSym g x)) u ↔ mask q u

lemma goodMask_const (R : ℕ) : GoodMask M R fun _ u => u ≤ R :=
  ⟨fun _ _ h => h, fun _ => MeasurableSet.const _, fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl,
    fun _ _ _ => Iff.rfl⟩

lemma listMaskRad_le {R : ℕ} {u : ℝ} (hu : u ≤ R) : listMaskRad R u ≤ 8 * R := by
  unfold listMaskRad
  have : ⌈u⌉₊ ≤ R := Nat.ceil_le.mpr hu
  omega

lemma goodMask_ball (t : ℝ) (R : ℕ) : GoodMask M R (ballMask M t R) where
  le _ _ h := h.1
  meas u := by
    unfold ballMask
    exact (MeasurableSet.const (u ≤ R)).inter (measurableSet_goodOn t _)
  loc u q q' h := by
    unfold ballMask
    refine and_congr_right fun hu => goodOn_congr fun x hx => h x (ball_mono (listMaskRad_le hu) hx)
  spin u a b q := by unfold ballMask; rw [goodOn_spin]
  sym u g q := by unfold ballMask; rw [goodOn_sym g (ball_image_sym _ g)]

/-- Index set of the terms of path length at most `R`. -/
def colIdx (d n R : ℕ) : Finset ((Fin n → Fin d) × (Fin n → LatticeSite)) :=
  Finset.univ ×ˢ Fintype.piFinset fun _ => latticeBall R

lemma mem_colIdx {d n R : ℕ} {p : (Fin n → Fin d) × (Fin n → LatticeSite)} :
    p ∈ colIdx d n R ↔ ∀ i, p.2 i ∈ latticeBall R := by
  simp [colIdx, Fintype.mem_piFinset]

lemma mem_ball_of_le {R : ℕ} {x : LatticeSite} {u : ℝ} (h1 : 1 + latNorm x ≤ u) (h2 : u ≤ R) :
    x ∈ latticeBall R := by
  rw [mem_ball]
  rw [latNorm_eq_len] at h1
  have : (len x : ℝ) ≤ R := by linarith
  exact_mod_cast this

section

variable {R : ℕ} {mask : (LatticeSite → M.G) → ℝ → Prop} {σ : ℝ}

lemma evalColor_eq_sum (hm : GoodMask M R mask) {n : ℕ} (c : ColorList M n σ) (q : LatticeSite → M.G) :
    evalColor T c (mask q) q = ∑ p ∈ colIdx M.dim n R,
      c.coeff p * if mask q (pathParam p.2) then ∏ i, relCoord M T q (p.2 i) (p.1 i) else 0 := by
  unfold evalColor
  refine tsum_eq_sum fun p hp => ?_
  rw [ite_eq_right, mul_zero]
  intro h
  exact hp (mem_colIdx.mpr fun i => mem_ball_of_le (le_pathParam p.2 i) (hm.le q _ h))

/-- Index set of the pairs of path length at most `R`. -/
def quadIdx (R : ℕ) : Finset (LatticeSite × LatticeSite) := latticeBall R ×ˢ latticeBall R

lemma evalQuad_eq_sum (hm : GoodMask M R mask) (c : FullQuadCoeffSpace σ) (q : LatticeSite → M.G) :
    evalQuad T c (mask q) q = ∑ p ∈ quadIdx R,
      c.coeff p * if mask q (pairPar p) then quadPacket M T q p else 0 := by
  unfold evalQuad
  refine tsum_eq_sum fun p hp => ?_
  rw [ite_eq_right, mul_zero]
  intro h
  have h1 : pairPar p ≤ R := hm.le q _ h
  have h2 := latNorm_nonneg p.1
  have h3 := latNorm_nonneg p.2
  have h4 := pairPar_eq p
  exact hp (Finset.mem_product.mpr ⟨mem_ball_of_le (by linarith) h1, mem_ball_of_le (by linarith) h1⟩)

lemma relCoord_local {X : Finset LatticeSite} {q q' : LatticeSite → M.G} (h : ∀ x ∈ X, q x = q' x)
    (h0 : ((0, 0) : LatticeSite) ∈ X) {x : LatticeSite} (hx : x ∈ X) (a : Fin M.dim) :
    relCoord M T q x a = relCoord M T q' x a := by
  unfold relCoord; rw [h x hx, h _ h0]

lemma ball_le8 (R : ℕ) : latticeBall R ⊆ latticeBall (8 * R) := ball_mono (by omega)

lemma evalColor_local (hm : GoodMask M R mask) {n : ℕ} (c : ColorList M n σ) :
    DependsOnSites (latticeBall (8 * R)) fun q => evalColor T c (mask q) q := fun q q' h => by
  simp only
  rw [evalColor_eq_sum hm, evalColor_eq_sum hm]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h1 : ∏ i, relCoord M T q (p.2 i) (p.1 i) = ∏ i, relCoord M T q' (p.2 i) (p.1 i) :=
    Finset.prod_congr rfl fun i _ => relCoord_local h (zero_mem_ball _) (ball_le8 R (mem_colIdx.mp hp i)) _
  rw [h1]
  simp only [hm.loc _ q q' h]

lemma quadPacket_local (hR : 1 ≤ R) {q q' : LatticeSite → M.G} (h : ∀ x ∈ latticeBall (8 * R), q x = q' x)
    {p : LatticeSite × LatticeSite} (hp : p ∈ quadIdx R) : quadPacket M T q p = quadPacket M T q' p := by
  obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
  have h3 : ∀ (g : Fin 8) {x : LatticeSite}, x ∈ latticeBall R → squareSym g x ∈ latticeBall (8 * R) :=
    fun g x hx => ball_le8 R (ball_image_sym R g ▸ Finset.mem_image_of_mem _ hx)
  unfold quadPacket
  rw [compS_local T fun x hx => h x (ball_mono (by omega) hx)]
  congr 2
  exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun a _ => by
    rw [relCoord_local h (zero_mem_ball _) (h3 g h1), relCoord_local h (zero_mem_ball _) (h3 g h2)]

lemma evalQuad_local (hR : 1 ≤ R) (hm : GoodMask M R mask) (c : FullQuadCoeffSpace σ) :
    DependsOnSites (latticeBall (8 * R)) fun q => evalQuad T c (mask q) q := fun q q' h => by
  simp only
  rw [evalQuad_eq_sum hm, evalQuad_eq_sum hm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [quadPacket_local hR h hp]
  simp only [hm.loc _ q q' h]

lemma evalColor_meas (hm : GoodMask M R mask) {n : ℕ} (c : ColorList M n σ) :
    Measurable fun q => evalColor T c (mask q) q := by
  simp only [evalColor_eq_sum hm]
  exact Finset.measurable_sum _ fun p _ => measurable_const.mul (Measurable.ite (hm.meas _)
    (Finset.measurable_prod _ fun i _ => measurable_relCoord T _ _) measurable_const)

lemma quadPacket_meas (p : LatticeSite × LatticeSite) : Measurable fun q => quadPacket M T q p := by
  unfold quadPacket
  exact (measurable_const.mul (Finset.measurable_sum _ fun g _ => Finset.measurable_sum _ fun a _ =>
    (measurable_relCoord T _ _).mul (measurable_relCoord T _ _))).sub
    (measurable_const.mul (measurable_compS T))

lemma evalQuad_meas (hm : GoodMask M R mask) (c : FullQuadCoeffSpace σ) :
    Measurable fun q => evalQuad T c (mask q) q := by
  simp only [evalQuad_eq_sum hm]
  exact Finset.measurable_sum _ fun p _ => measurable_const.mul (Measurable.ite (hm.meas _)
    (quadPacket_meas p) measurable_const)

lemma evalColor_spin' (hT : IsLieFrame M T) (hm : GoodMask M R mask) {n : ℕ} {c : ColorList M n σ}
    (hc : c.IsInvariant T) (u v : M.G) (q : LatticeSite → M.G) :
    evalColor T c (mask fun x => u * q x * v) (fun x => u * q x * v) = evalColor T c (mask q) q := by
  rw [evalColor_eq_sum hm, evalColor_eq_sum hm]
  unfold colIdx
  rw [Finset.sum_product_right, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [hm.spin]
  by_cases h : mask q (pathParam r)
  · simp only [ite_eq_left h]
    exact sum_color_spin hT hc r u v q
  · simp only [ite_eq_right h]

lemma evalQuad_spin' (hT : IsLieFrame M T) (hm : GoodMask M R mask) (c : FullQuadCoeffSpace σ) (u v : M.G)
    (q : LatticeSite → M.G) :
    evalQuad T c (mask fun x => u * q x * v) (fun x => u * q x * v) = evalQuad T c (mask q) q := by
  rw [evalQuad_spin hT, evalQuad_eq_sum hm]
  unfold evalQuad
  simp only [hm.spin]
  exact evalQuad_eq_sum hm c q

lemma evalColor_sym' (hm : GoodMask M R mask) {n : ℕ} {c : ColorList M n σ} (hc : c.IsInvariant T)
    (q : LatticeSite → M.G) (g : Fin 8) :
    evalColor T c (mask fun x => q (squareSym g x)) (fun x => q (squareSym g x)) =
      evalColor T c (mask q) q := by
  let e : (Fin n → Fin M.dim) × (Fin n → LatticeSite) ≃ (Fin n → Fin M.dim) × (Fin n → LatticeSite) :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.piCongrRight fun _ => symEquiv g)
  unfold evalColor
  conv_rhs => rw [← e.tsum_eq]
  refine tsum_congr fun p => ?_
  have h1 : (e p).1 = p.1 := rfl
  have h2 : (e p).2 = fun i => squareSym g (p.2 i) := rfl
  have h3 : c.coeff (e p) = c.coeff p := hc.2 g p.2 p.1
  have h4 : pathParam (e p).2 = pathParam p.2 := by
    rw [h2]; unfold pathParam
    exact congrArg _ (Finset.sum_congr rfl fun i _ => latNorm_sym g (p.2 i))
  rw [h3, h4, h1, h2]
  simp only [relCoord_sym, hm.sym]

lemma evalQuad_sym' (hm : GoodMask M R mask) (c : FullQuadCoeffSpace σ) (q : LatticeSite → M.G) (g : Fin 8) :
    evalQuad T c (mask fun x => q (squareSym g x)) (fun x => q (squareSym g x)) =
      evalQuad T c (mask q) q := by
  unfold evalQuad
  simp only [quadPacket_sym, hm.sym]

end

/-! ### 3. Bounds -/

lemma sum_coeff_le {ι : Type*} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (c : WeightedL1 ι w) (S : Finset ι) :
    ∑ i ∈ S, |c.coeff i| * w i ≤ weightedL1Norm c :=
  c.summable.sum_le_tsum S fun i _ => mul_nonneg (abs_nonneg _) (hw i)

theorem exists_color_bounds (hT : IsLieFrame M T) {n : ℕ} (hn : 3 ≤ n) {σ : ℝ} (hσ : 0 < σ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (c : ColorList M n σ) (t : ℝ), 0 < t → t ≤ 1 → ∀ R : ℕ,
      C8Bound M T latNorm t {q | SmallOn M (4 * t) (latticeBall (8 * R)) q}
        (fun q => evalColor T c (fun u => u ≤ R) q) (C * weightedL1Norm c * t ^ 3) ∧
      ∀ mask, GoodMask M R mask → ∀ q, |evalColor T c (mask q) q| ≤ C * weightedL1Norm c := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_c8_monomial hT n
  obtain ⟨C₂, hC₂, h2⟩ := exists_pow_le_exp (64 * n) hσ
  let G : ℝ := 1 + ∑ a, Real.sqrt (frobNormSq (T a)) * (2 * Real.sqrt M.repDim)
  have hG : 1 ≤ G := le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => by positivity)
  have hw : ∀ p : (Fin n → Fin M.dim) × (Fin n → LatticeSite), 0 ≤ pathWeight σ (pathParam p.2) :=
    fun p => by unfold pathWeight; positivity
  refine ⟨C₁ * C₂ + G ^ n, le_add_of_nonneg_of_le (by positivity) (one_le_pow₀ hG), fun c t ht ht1 R => ?_⟩
  have hc : 0 ≤ weightedL1Norm c := weightedL1Norm_nonneg hw c
  constructor
  · simp only [evalColor_eq_sum (goodMask_const (M := M) R)]
    have h3 : ∀ p ∈ colIdx M.dim n R, C8Bound M T latNorm t {q | SmallOn M (4 * t) (latticeBall (8 * R)) q}
        (fun q => c.coeff p * if pathParam p.2 ≤ R then ∏ i, relCoord M T q (p.2 i) (p.1 i) else 0)
        (|c.coeff p| * (C₁ * t ^ 3 * (C₂ * pathWeight σ (pathParam p.2)))) := fun p hp => by
      refine C8Bound.const_mul ?_ _
      split_ifs
      · refine (h1 t ht ht1 p.1 p.2 _ fun i => path_subset_of_mem_ball (ball_le8 R (mem_colIdx.mp hp i))).weaken
          subset_rfl ?_
        have h4 : ∏ i, (1 + latNorm (p.2 i)) ^ 64 ≤ C₂ * pathWeight σ (pathParam p.2) := by
          have h5 := one_le_pathParam p.2
          calc ∏ i, (1 + latNorm (p.2 i)) ^ 64 ≤ ∏ _i : Fin n, pathParam p.2 ^ 64 :=
                prod_le_prod_nonneg _ (fun i _ => by have := latNorm_nonneg (p.2 i); positivity) fun i _ =>
                  pow_le_pow_left₀ (by have := latNorm_nonneg (p.2 i); positivity) (le_pathParam p.2 i) _
            _ = pathParam p.2 ^ (64 * n) := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
            _ ≤ C₂ * Real.exp (σ * pathParam p.2) := h2 _ (by linarith)
            _ ≤ C₂ * pathWeight σ (pathParam p.2) := by gcongr; exact exp_le_pathWeight σ (by linarith)
        have h6 : t ^ n ≤ t ^ 3 := pow_le_pow_of_le_one ht.le ht1 (by omega)
        have h7 : 0 ≤ ∏ i, (1 + latNorm (p.2 i)) ^ 64 :=
          Finset.prod_nonneg fun i _ => by have := latNorm_nonneg (p.2 i); positivity
        gcongr
      · exact C8Bound.zero (by have := hw p; positivity)
    refine (C8Bound.sum _ h3).weaken subset_rfl ?_
    calc ∑ p ∈ colIdx M.dim n R, |c.coeff p| * (C₁ * t ^ 3 * (C₂ * pathWeight σ (pathParam p.2)))
        = C₁ * C₂ * t ^ 3 * ∑ p ∈ colIdx M.dim n R, |c.coeff p| * pathWeight σ (pathParam p.2) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
      _ ≤ C₁ * C₂ * t ^ 3 * weightedL1Norm c := by gcongr; exact sum_coeff_le hw c _
      _ ≤ (C₁ * C₂ + G ^ n) * weightedL1Norm c * t ^ 3 := by
          have : 0 ≤ G ^ n * weightedL1Norm c * t ^ 3 := by positivity
          linarith
  · intro mask hm q
    rw [evalColor_eq_sum hm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ p ∈ colIdx M.dim n R, |c.coeff p * if mask q (pathParam p.2) then
          ∏ i, relCoord M T q (p.2 i) (p.1 i) else 0|
        ≤ ∑ p ∈ colIdx M.dim n R, G ^ n * (|c.coeff p| * pathWeight σ (pathParam p.2)) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [abs_mul]
          have h3 : |if mask q (pathParam p.2) then ∏ i, relCoord M T q (p.2 i) (p.1 i) else 0| ≤ G ^ n := by
            split_ifs
            · rw [Finset.abs_prod]
              refine (prod_le_prod_nonneg _ (fun i _ => abs_nonneg _) fun i _ => ?_).trans (by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] : ∏ _i : Fin n, G ≤ G ^ n)
              refine (abs_rel_le (M := M) (T (p.1 i)) (p.2 i) q).trans ?_
              exact (Finset.single_le_sum (f := fun a => Real.sqrt (frobNormSq (T a)) * (2 * Real.sqrt M.repDim))
                (fun a _ => by positivity) (Finset.mem_univ (p.1 i))).trans (le_add_of_nonneg_left zero_le_one)
            · rw [abs_zero]; positivity
          have h4 := one_le_pathWeight hσ (zero_le_one.trans (one_le_pathParam p.2))
          calc |c.coeff p| * _ ≤ |c.coeff p| * G ^ n := by gcongr
            _ ≤ |c.coeff p| * G ^ n * pathWeight σ (pathParam p.2) :=
                le_mul_of_one_le_right (by positivity) h4
            _ = _ := by ring
      _ ≤ G ^ n * weightedL1Norm c := by rw [← Finset.mul_sum]; gcongr; exact sum_coeff_le hw c _
      _ ≤ (C₁ * C₂ + G ^ n) * weightedL1Norm c := by gcongr; exact le_add_of_nonneg_left (by positivity)

lemma pairWt_le_par (p : LatticeSite × LatticeSite) : pairWt p ≤ pairPar p ^ 128 := by
  have h1 := latNorm_nonneg p.1
  have h2 := latNorm_nonneg p.2
  rw [pairPar_eq]
  unfold pairWt
  rw [show 128 = 64 + 64 by norm_num, pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) _) (pow_le_pow_left₀ (by linarith) (by linarith) _)
    (by positivity) (by positivity)

lemma exists_packet_le {β : Type} [Fintype β] (E : β → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : LatticeSite × LatticeSite) (q : LatticeSite → M.G), |packet T E p q| ≤ C * pairWt p := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_compS_le T
  let b : β → ℝ := fun k => Real.sqrt (frobNormSq (E k)) * (2 * Real.sqrt M.repDim)
  have hb : ∀ k, 0 ≤ b k := fun k => by positivity
  refine ⟨1 + ∑ k, b k * b k + C₁, by
    have : 0 ≤ ∑ k, b k * b k := Finset.sum_nonneg fun k _ => mul_nonneg (hb k) (hb k)
    linarith, fun p q => ?_⟩
  have h2 : |(1 / 8 : ℝ) * ∑ g : Fin 8, ∑ k, rel M (E k) (squareSym g p.1) q * rel M (E k) (squareSym g p.2) q| ≤
      ∑ k, b k * b k := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    have h3 : ∀ g : Fin 8, |∑ k, rel M (E k) (squareSym g p.1) q * rel M (E k) (squareSym g p.2) q| ≤
        ∑ k, b k * b k := fun g => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by
      rw [abs_mul]
      exact mul_le_mul (abs_rel_le _ _ _) (abs_rel_le _ _ _) (abs_nonneg _) (hb k))
    have h4 := (Finset.abs_sum_le_sum_abs (fun g : Fin 8 => ∑ k, rel M (E k) (squareSym g p.1) q *
      rel M (E k) (squareSym g p.2) q) Finset.univ).trans (Finset.sum_le_sum fun g _ => h3 g)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
    push_cast at h4
    linarith
  have h5 := one_le_pairWt p
  have h6 : 0 ≤ ∑ k, b k * b k := Finset.sum_nonneg fun k _ => mul_nonneg (hb k) (hb k)
  unfold packet
  have h7 := mul_le_mul (abs_dot_le_pairWt p) (h1 q) (abs_nonneg _) (by linarith : 0 ≤ pairWt p)
  refine (abs_sub _ _).trans ((add_le_add h2 ((abs_mul _ _).trans_le h7)).trans ?_)
  nlinarith

theorem exists_quad_bounds (hT : IsLieFrame M T) {σ : ℝ} (hσ : 0 < σ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (c : FullQuadCoeffSpace σ) (t : ℝ), 0 < t → t ≤ 1 → ∀ R : ℕ, 1 ≤ R →
      C8Bound M T latNorm t {q | SmallOn M (4 * t) (latticeBall (8 * R)) q}
        (fun q => evalQuad T c (fun u => u ≤ R) q) (C * weightedL1Norm c * t ^ 2) ∧
      ∀ mask, GoodMask M R mask → ∀ q, |evalQuad T c (mask q) q| ≤ C * weightedL1Norm c := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_c8_packet hT T
  obtain ⟨C₂, hC₂, h2⟩ := exists_pow_le_exp 128 hσ
  obtain ⟨C₃, hC₃, h3⟩ := exists_packet_le (M := M) (T := T) T
  have hw : ∀ p : LatticeSite × LatticeSite, 0 ≤ quadPacketWeight σ p := fun p => (quadPacketWeight_pos σ p).le
  have hwt : ∀ p : LatticeSite × LatticeSite, pairWt p ≤ C₂ * quadPacketWeight σ p := fun p => by
    have h4 : 0 ≤ pairPar p := by
      rw [pairPar_eq]; have := latNorm_nonneg p.1; have := latNorm_nonneg p.2; linarith
    calc pairWt p ≤ pairPar p ^ 128 := pairWt_le_par p
      _ ≤ C₂ * Real.exp (σ * pairPar p) := h2 _ h4
      _ ≤ C₂ * quadPacketWeight σ p := by
          gcongr; exact (exp_le_pathWeight σ h4).trans (pathWeight_le_quad p)
  refine ⟨(C₁ + C₃) * C₂, one_le_mul_of_one_le_of_one_le (by linarith) hC₂, fun c t ht ht1 R hR => ?_⟩
  have hc : 0 ≤ weightedL1Norm c := weightedL1Norm_nonneg hw c
  constructor
  · simp only [evalQuad_eq_sum (goodMask_const (M := M) R)]
    have h4 : ∀ p ∈ quadIdx R, C8Bound M T latNorm t {q | SmallOn M (4 * t) (latticeBall (8 * R)) q}
        (fun q => c.coeff p * if pairPar p ≤ R then quadPacket M T q p else 0)
        (|c.coeff p| * (C₁ * t ^ 2 * (C₂ * quadPacketWeight σ p))) := fun p hp => by
      refine C8Bound.const_mul ?_ _
      obtain ⟨h5, h6⟩ := Finset.mem_product.mp hp
      have h7 : ∀ (g : Fin 8) {x : LatticeSite}, x ∈ latticeBall R → path (squareSym g x) ⊆ latticeBall (8 * R) :=
        fun g x hx => path_subset_of_mem_ball (ball_le8 R (ball_image_sym R g ▸ Finset.mem_image_of_mem _ hx))
      split_ifs
      · refine (h1 t ht ht1 p _ (ball_mono (by omega)) fun g =>
          ⟨reach_of_path (h7 g h5), reach_of_path (h7 g h6)⟩).weaken subset_rfl ?_
        gcongr
        exact hwt p
      · exact C8Bound.zero (by have := hw p; positivity)
    refine (C8Bound.sum _ h4).weaken subset_rfl ?_
    calc ∑ p ∈ quadIdx R, |c.coeff p| * (C₁ * t ^ 2 * (C₂ * quadPacketWeight σ p))
        = C₁ * C₂ * t ^ 2 * ∑ p ∈ quadIdx R, |c.coeff p| * quadPacketWeight σ p := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
      _ ≤ C₁ * C₂ * t ^ 2 * weightedL1Norm c := by gcongr; exact sum_coeff_le hw c _
      _ ≤ (C₁ + C₃) * C₂ * weightedL1Norm c * t ^ 2 := by
          have : 0 ≤ C₃ * C₂ * weightedL1Norm c * t ^ 2 := by positivity
          linarith
  · intro mask hm q
    rw [evalQuad_eq_sum hm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ p ∈ quadIdx R, |c.coeff p * if mask q (pairPar p) then quadPacket M T q p else 0|
        ≤ ∑ p ∈ quadIdx R, C₃ * C₂ * (|c.coeff p| * quadPacketWeight σ p) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [abs_mul]
          have h4 : |if mask q (pairPar p) then quadPacket M T q p else 0| ≤ C₃ * (C₂ * quadPacketWeight σ p) := by
            split_ifs
            · exact (h3 p q).trans (by gcongr; exact hwt p)
            · rw [abs_zero]; have := hw p; positivity
          calc |c.coeff p| * _ ≤ |c.coeff p| * (C₃ * (C₂ * quadPacketWeight σ p)) := by gcongr
            _ = _ := by ring
      _ ≤ C₃ * C₂ * weightedL1Norm c := by rw [← Finset.mul_sum]; gcongr; exact sum_coeff_le hw c _
      _ ≤ (C₁ + C₃) * C₂ * weightedL1Norm c := by gcongr; linarith

/-! ### 4. The term -/

/-- The lists at two couplings differ by one local term. -/
theorem exists_listTerms (hT : IsLieFrame M T) {σ : ℝ} (hσ : 0 < σ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ R : ℕ, 1 ≤ R → ∀ (A A' B : ℝ), 0 ≤ B →
    ∀ P : CanonLists M σ, P.CapLe B → P.IsInvariant T → ∀ b b' : ℝ,
    ∃ 𝒯 : Terms M T t R A (Real.exp A * (C * B * (3 * |b - b'| * t ^ 3 + |b⁻¹ - b'⁻¹| * t ^ 2))) A'
        (Real.exp A' * (2 * (C * B * (3 * |b - b'| + |b⁻¹ - b'⁻¹|)))) Unit,
      ∀ k q, ∑' i, 𝒯.g k i q = listsAt T P b (ballMask M t R q) q - listsAt T P b' (ballMask M t R q) q := by
  obtain ⟨C₄, hC₄, h4⟩ := exists_color_bounds hT (n := 4) (by norm_num) hσ
  obtain ⟨C₅, hC₅, h5⟩ := exists_color_bounds hT (n := 5) (by norm_num) hσ
  obtain ⟨C₆, hC₆, h6⟩ := exists_color_bounds hT (n := 6) (by norm_num) hσ
  obtain ⟨C₂, hC₂, h2⟩ := exists_quad_bounds hT hσ
  refine ⟨C₄ + C₅ + C₆ + C₂, by linarith, fun t ht ht1 R hR A A' B hB P hP hinv b b' => ?_⟩
  set C := C₄ + C₅ + C₆ + C₂ with hC
  have hC0 : 0 ≤ C := by linarith
  obtain ⟨p4, -, p5, -, p6, -, pj⟩ := hP
  obtain ⟨i4, i5, -, i6, -⟩ := hinv
  set δ := |b - b'|
  set δ' := |b⁻¹ - b'⁻¹|
  have hδ : 0 ≤ δ := abs_nonneg _
  have hδ' : 0 ≤ δ' := abs_nonneg _
  let D : ((LatticeSite → M.G) → ℝ → Prop) → (LatticeSite → M.G) → ℝ := fun mask q =>
    (b - b') * (evalColor T P.P4 (mask q) q + evalColor T P.P5 (mask q) q + evalColor T P.P6 (mask q) q) +
      (b⁻¹ - b'⁻¹) * evalQuad T P.J2 (mask q) q
  have hD : ∀ mask q, listsAt T P b (mask q) q - listsAt T P b' (mask q) q = D mask q := fun mask q => by
    unfold listsAt; simp only [D]; ring
  let N : ℝ := C * B * (3 * δ * t ^ 3 + δ' * t ^ 2)
  let K : ℝ := C * B * (3 * δ + δ')
  have hK : 0 ≤ K := by positivity
  have hm0 := goodMask_const (M := M) R
  have hm1 := goodMask_ball (M := M) t R
  have hloc : ∀ mask, GoodMask M R mask → DependsOnSites (latticeBall (8 * R)) (D mask) :=
    fun mask hm q q' h => by
      have e4 := evalColor_local (T := T) hm P.P4 q q' h
      have e5 := evalColor_local (T := T) hm P.P5 q q' h
      have e6 := evalColor_local (T := T) hm P.P6 q q' h
      have e2 := evalQuad_local (T := T) hR hm P.J2 q q' h
      simp only at e4 e5 e6 e2
      simp only [D, e4, e5, e6, e2]
  have hmeas : ∀ mask, GoodMask M R mask → Measurable (D mask) := fun mask hm =>
    (measurable_const.mul (((evalColor_meas hm _).add (evalColor_meas hm _)).add (evalColor_meas hm _))).add
      (measurable_const.mul (evalQuad_meas hm _))
  have hspin : ∀ mask, GoodMask M R mask → ∀ (u v : M.G) q, D mask (fun x => u * q x * v) = D mask q :=
    fun mask hm u v q => by
      simp only [D, evalColor_spin' hT hm i4, evalColor_spin' hT hm i5, evalColor_spin' hT hm i6,
        evalQuad_spin' hT hm]
  have hsym : ∀ mask, GoodMask M R mask → ∀ (g : Fin 8) q, D mask (fun x => q (squareSym g x)) = D mask q :=
    fun mask hm g q => by
      simp only [D, evalColor_sym' hm i4, evalColor_sym' hm i5, evalColor_sym' hm i6, evalQuad_sym' hm]
  have hbd : ∀ mask, GoodMask M R mask → ∀ q, |D mask q| ≤ K := fun mask hm q => by
    have e4 := ((h4 P.P4 t ht ht1 R).2 mask hm q).trans (mul_le_mul_of_nonneg_left p4 (by linarith))
    have e5 := ((h5 P.P5 t ht ht1 R).2 mask hm q).trans (mul_le_mul_of_nonneg_left p5 (by linarith))
    have e6 := ((h6 P.P6 t ht ht1 R).2 mask hm q).trans (mul_le_mul_of_nonneg_left p6 (by linarith))
    have e2 := ((h2 P.J2 t ht ht1 R hR).2 mask hm q).trans (mul_le_mul_of_nonneg_left pj (by linarith))
    have c4 : C₄ * B ≤ C * B := by gcongr; linarith
    have c5 : C₅ * B ≤ C * B := by gcongr; linarith
    have c6 : C₆ * B ≤ C * B := by gcongr; linarith
    have c2 : C₂ * B ≤ C * B := by gcongr; linarith
    simp only [D]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h7 : |evalColor T P.P4 (mask q) q + evalColor T P.P5 (mask q) q + evalColor T P.P6 (mask q) q| ≤
        3 * (C * B) := by
      refine (abs_add_three _ _ _).trans ?_
      linarith
    calc δ * _ + δ' * _ ≤ δ * (3 * (C * B)) + δ' * (C * B) := by gcongr; exact e2.trans c2
      _ = K := by simp only [K]; ring
  have hc8 : C8Bound M T latNorm t {q | SmallOn M (4 * t) (latticeBall (8 * R)) q} (D fun _ u => u ≤ R) N := by
    have e4 := (h4 P.P4 t ht ht1 R).1
    have e5 := (h5 P.P5 t ht ht1 R).1
    have e6 := (h6 P.P6 t ht ht1 R).1
    have e2 := (h2 P.J2 t ht ht1 R hR).1
    refine ((((e4.add e5).add e6).const_mul (b - b')).add (e2.const_mul (b⁻¹ - b'⁻¹))).weaken subset_rfl ?_
    have c4 : C₄ * weightedL1Norm P.P4 * t ^ 3 ≤ C * B * t ^ 3 := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left p4 (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) hB)) (by positivity)
    have c5 : C₅ * weightedL1Norm P.P5 * t ^ 3 ≤ C * B * t ^ 3 := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left p5 (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) hB)) (by positivity)
    have c6 : C₆ * weightedL1Norm P.P6 * t ^ 3 ≤ C * B * t ^ 3 := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left p6 (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) hB)) (by positivity)
    have c2 : C₂ * weightedL1Norm P.J2 * t ^ 2 ≤ C * B * t ^ 2 := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left pj (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) hB)) (by positivity)
    calc δ * _ + δ' * _ ≤ δ * (C * B * t ^ 3 + C * B * t ^ 3 + C * B * t ^ 3) + δ' * (C * B * t ^ 2) := by gcongr
      _ = N := by simp only [N]; ring
  refine ⟨{ supp := fun _ => latticeBall (8 * R)
            load := fun _ => 1
            f := fun _ _ => D fun _ u => u ≤ R
            g := fun _ _ => D (ballMask M t R)
            N := fun _ => N
            K := fun _ => K
            shape := fun _ => ⟨le_rfl, zero_mem_ball _, ball_connected _, ball_record R le_rfl⟩
            fin := fun X s => Set.toFinite _
            sq := fun _ s => ball_image_sym _ s
            short := fun _ _ _ => ⟨rfl, rfl⟩
            f_local := fun _ _ => hloc _ hm0
            g_local := fun _ _ => hloc _ hm1
            f_meas := fun _ _ => hmeas _ hm0
            g_meas := fun _ _ => hmeas _ hm1
            f_spin := fun _ _ => hspin _ hm0
            g_spin := fun _ _ => hspin _ hm1
            f_sym := fun _ _ => hsym _ hm0
            g_sym := fun _ _ => hsym _ hm1
            N_nonneg := fun _ => by positivity
            f_bound := fun _ _ => hc8
            N_sum := fun S => ?_
            g_le := fun _ _ => hbd _ hm1
            K_sum := fun S => ?_
            g_eq := fun _ _ q hq => ?_
            f_one := fun _ => ?_
            f_aff := fun _ A₁ A₂ => ?_ }, fun k q => ?_⟩
  · refine (Finset.sum_le_univ_sum_of_nonneg fun i => by positivity).trans (le_of_eq ?_)
    simp [N]
  · refine (Finset.sum_le_univ_sum_of_nonneg fun i => by positivity).trans ?_
    simp only [Finset.univ_unique, Finset.sum_singleton, Nat.cast_one, mul_one]
    have h7 : N ≤ K := by
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (mul_nonneg hC0 hB)
      · exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ ht.le ht1)
      · exact mul_le_of_le_one_right hδ' (pow_le_one₀ ht.le ht1)
    gcongr
    linarith
  · have h7 : ∀ u : ℝ, ballMask M t R q u ↔ u ≤ R := fun u =>
      ⟨fun h => h.1, fun h => ⟨h, fun e h1 h2 => hq e (ball_mono (listMaskRad_le h) h1)
        (ball_mono (listMaskRad_le h) h2)⟩⟩
    have h8 : ballMask M t R q = fun u => u ≤ (R : ℝ) := funext fun u => propext (h7 u)
    simp only [D, h8]
  · have h7 := hD (fun _ u => u ≤ R) fun _ => (1 : M.G)
    rw [listsAt_const, listsAt_const, sub_zero] at h7
    exact h7.symm
  · have hcol : ∀ {n : ℕ}, 3 ≤ n → ∀ c : ColorList M n σ,
        AffHess T A₁ A₂ (fun q => evalColor T c (fun u => u ≤ R) q) 0 := fun {n} hn c => by
      simp only [evalColor_eq_sum hm0]
      refine (AffHess.sum _ fun p _ => (?_ : AffHess T A₁ A₂ _ 0)).congr (by simp)
      refine AffHess.congr (AffHess.const_mul (c := 0) ?_ _) (mul_zero _)
      split_ifs
      · exact affHess_monomial hT hn p.1 p.2
      · exact AffHess.const 0
    have hq : AffHess T A₁ A₂ (fun q => evalQuad T P.J2 (fun u => u ≤ R) q) 0 := by
      simp only [evalQuad_eq_sum hm0]
      refine (AffHess.sum _ fun p _ => (?_ : AffHess T A₁ A₂ _ 0)).congr (by simp)
      refine AffHess.congr (AffHess.const_mul (c := 0) ?_ _) (mul_zero _)
      split_ifs
      · exact affHess_packet hT T (frame_basis hT) p
      · exact AffHess.const 0
    exact ((((hcol (by norm_num) P.P4).add (hcol (by norm_num) P.P5)).add (hcol (by norm_num) P.P6)).const_mul
      (b - b')).add (hq.const_mul (b⁻¹ - b'⁻¹)) |>.congr (by ring)
  · rw [hD (ballMask M t R) q]
    exact tsum_eq_single () fun b hb => absurd (Subsingleton.elim b ()) hb

end Extract

end PCMMassGap
