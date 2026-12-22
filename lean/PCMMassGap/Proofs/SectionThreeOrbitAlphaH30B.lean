-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitAlphaF30B
public import PCMMassGap.Proofs.SectionThreeOrbitAlphaG30B
public import PCMMassGap.Proofs.SectionThreeOrbitAlphaTann30B
import Mathlib

/-!
# Section 3, the canonical orbit: `α_h`, the trace of the affine form

The part of degree two of the second order, at the two slowly varying fields of a torus in one color, tends per site to its value at an
affine field. The mean of the step gives the source of Section 4 for the sum over the colors.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open Filter Topology

/-- The affine field in the direction `i` and the color `a`. -/
def alpDir {d : ℕ} (i : Bool) (a : Fin d) (y : CLeg d) : ℝ := if y.2 = a then (alpCo i y.1 : ℝ) else 0

section Two

variable {d : ℕ}

/-- The two letters of the monomials of degree two. -/
lemma alp_two_letters (P : Fam (CLeg d)) : ∃ u v : (alpPart 2 P).ι → CLeg d, ∀ k, (alpPart 2 P).m k = [u k, v k] := by
  have h : ∀ k : (alpPart 2 P).ι, ∃ p : CLeg d × CLeg d, (alpPart 2 P).m k = [p.1, p.2] := fun k => by
    obtain ⟨a, b, h⟩ := List.length_eq_two.mp k.2
    exact ⟨(a, b), h⟩
  choose p hp using h
  exact ⟨fun k => (p k).1, fun k => (p k).2, hp⟩

variable {A B ρ : ℝ} {P : Fam (CLeg d)} {u v : (alpPart 2 P).ι → CLeg d}

/-- The value of the part of degree two at a field below the weight. -/
lemma alp_two_ev (hA : 0 ≤ A) (h : P.NormLe A (cwt ρ) B) (huv : ∀ k, (alpPart 2 P).m k = [u k, v k]) {Z : CLeg d → ℝ} {S : ℝ}
    (hZ : ∀ y, |Z y| ≤ S * cwt ρ y) :
    (Summable fun k => ((alpPart 2 P).a k).1 * (Z (u k) * Z (v k))) ∧
      ((alpPart 2 P).ev Z).1 = ∑' k, ((alpPart 2 P).a k).1 * (Z (u k) * Z (v k)) := by
  have hs := (alpPart_normLe 2 h).summable_ev hA (fun y => (cwt_pos ρ y).le) (alpPart_homog 2 P) hZ
  have h1 := hs.hasSum.map (AddMonoidHom.fst ℝ ℝ) continuous_fst
  have e : ∀ k, ((alpPart 2 P).term Z k).1 = ((alpPart 2 P).a k).1 * (Z (u k) * Z (v k)) := fun k => by
    unfold Fam.term
    rw [huv k]; simp; ring
  have h2 : HasSum (fun k => ((alpPart 2 P).a k).1 * (Z (u k) * Z (v k))) ((alpPart 2 P).ev Z).1 := by
    have e' : (fun k => ((alpPart 2 P).a k).1 * (Z (u k) * Z (v k))) = (AddMonoidHom.fst ℝ ℝ) ∘ ((alpPart 2 P).term Z) :=
      funext fun k => (e k).symm
    rw [e']; exact h1
  exact ⟨h2.summable, h2.tsum_eq.symm⟩

lemma alpLen_le_cwt (hρ : 0 < ρ) (y : CLeg d) : alpLen y.1 ≤ ρ⁻¹ * cwt ρ y := by
  have h1 : latDist 0 y.1 = alpLen y.1 := by unfold latDist alpLen; simp
  unfold cwt
  rw [h1, ← div_eq_inv_mul, le_div_iff₀ hρ]
  linarith [Real.add_one_le_exp (ρ * alpLen y.1)]

lemma alpDir_le (hρ : 0 < ρ) (i : Bool) (a : Fin d) (y : CLeg d) : |alpDir i a y| ≤ ρ⁻¹ * cwt ρ y := by
  have h1 := alpLen_le_cwt hρ y
  unfold alpDir
  split_ifs
  · exact (alpCo_le i y.1).trans h1
  · rw [abs_zero]; exact (alpLen_nonneg _).trans h1

/-- Coefficients of the terms with both letters in the color `a`. -/
noncomputable def alpCol (P : Fam (CLeg d)) (u v : (alpPart 2 P).ι → CLeg d) (a : Fin d) (k : (alpPart 2 P).ι) : ℝ :=
  if (u k).2 = a ∧ (v k).2 = a then ((alpPart 2 P).a k).1 else 0

lemma alp_col_dom (hA : 0 ≤ A) (hρ : 0 < ρ) (h : P.NormLe A (cwt ρ) B) (huv : ∀ k, (alpPart 2 P).m k = [u k, v k]) (i : Bool)
    (a : Fin d) : Summable fun k => |alpCol P u v a k| * (|(alpCo i (u k).1 : ℝ)| * |(alpCo i (v k).1 : ℝ)|) := by
  have h1 := ((alpPart_normLe 2 h).summable hA fun y => (cwt_pos ρ y).le).mul_left (ρ⁻¹ * ρ⁻¹)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) h1
  have h2 : |alpCol P u v a k| ≤ pairNorm A ((alpPart 2 P).a k) := by
    unfold alpCol
    split_ifs
    · exact (norm_fst_le _).trans (norm_le_pairNorm hA _)
    · rw [abs_zero]; exact pairNorm_nonneg hA _
  have h3 : ∀ y : CLeg d, |(alpCo i y.1 : ℝ)| ≤ ρ⁻¹ * cwt ρ y := fun y => (alpCo_le i y.1).trans (alpLen_le_cwt hρ y)
  have hc := fun y : CLeg d => (cwt_pos ρ y).le
  rw [huv k]
  simp only [mprod_cons, mprod_nil, mul_one]
  calc _ ≤ pairNorm A ((alpPart 2 P).a k) * ((ρ⁻¹ * cwt ρ (u k)) * (ρ⁻¹ * cwt ρ (v k))) :=
        mul_le_mul h2 (mul_le_mul (h3 _) (h3 _) (abs_nonneg _) (mul_nonneg (by positivity) (hc _)))
          (by positivity) (pairNorm_nonneg hA _)
    _ = _ := by ring

/-- The value at the affine field in one direction and one color. -/
lemma alp_two_dir (hA : 0 ≤ A) (hρ : 0 < ρ) (h : P.NormLe A (cwt ρ) B) (huv : ∀ k, (alpPart 2 P).m k = [u k, v k]) (i : Bool)
    (a : Fin d) : ((alpPart 2 P).ev (alpDir i a)).1 =
      ∑' k, alpCol P u v a k * ((alpCo i (u k).1 : ℝ) * (alpCo i (v k).1 : ℝ)) := by
  rw [(alp_two_ev hA h huv (alpDir_le hρ i a)).2]
  refine tsum_congr fun k => ?_
  unfold alpDir alpCol
  by_cases h1 : (u k).2 = a <;> by_cases h2 : (v k).2 = a <;> simp [h1, h2]

/-- The value at the increments of the two slowly varying fields. -/
lemma alp_two_wave (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (h : P.NormLe A (cwt ρ) B) (huv : ∀ k, (alpPart 2 P).m k = [u k, v k]) (n : ℕ)
    [NeZero n] (i : Bool) (a : Fin d) (O : TorusSite n) :
    ∑ j : Bool, ((alpPart 2 P).ev fun y => alpSee (alpMono (alpWave n i j) a) O y - alpMono (alpWave n i j) a O y.2).1 =
      ∑' k, alpCol P u v a k * alpKap n (alpCo i (u k).1) (alpCo i (v k).1) := by
  have hb : ∀ (j : Bool) (y : CLeg d), |alpSee (alpMono (alpWave n i j) a) O y - alpMono (alpWave n i j) a O y.2| ≤
      (2 * n) * cwt ρ y := fun j y => by
    have h1 : ∀ x b, |alpMono (alpWave n i j) a x b| ≤ n := fun x b => by
      unfold alpMono; split_ifs
      · exact alpWave_le n i j x
      · simp
    refine ((abs_sub _ _).trans (add_le_add (h1 _ _) (h1 _ _))).trans ?_
    calc (n : ℝ) + n = 2 * n * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (one_le_cwt hρ y) (by positivity)
  have h1 := fun j => alp_two_ev hA h huv (hb j)
  simp only [fun j => (h1 j).2]
  rw [← Summable.tsum_finsetSum fun j _ => (h1 j).1]
  refine tsum_congr fun k => ?_
  rw [← alp_wave_pair n i O (u k).1 (v k).1, ← Finset.mul_sum]
  unfold alpCol alpSee alpMono
  by_cases h1 : (u k).2 = a <;> by_cases h2 : (v k).2 = a <;> simp [h1, h2]

end Two

section Model

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ β B r : ℝ}
  {s : DI M L σ β} {V : Fin 4 → Fam (Leg M.dim)}

/-- The part of degree two does not change under constant shifts. -/
lemma alp_shift_two (H : TorCtx M T L fam spec τ) (hσ : 0 < σ) (hB : 0 ≤ B) (hr : 0 < r)
    (hV : VertexOrders M T fam spec s τ B r V) (hl : s.l.IsInvariant T) {Y : CLeg M.dim → ℝ} {R : ℝ} (hY : ∀ y, |Y y| ≤ R)
    (w : Fin M.dim → ℝ) : ((alpPart 2 (kFam L (planeCov fam s.h) V 2)).ev fun y => Y y + w y.2).1 =
      ((alpPart 2 (kFam L (planeCov fam s.h) V 2)).ev Y).1 := by
  have hτ : 0 ≤ τ / 200 := by have := H.τ_pos; positivity
  have hR : 0 ≤ R := (abs_nonneg _).trans (hY (0, ⟨0, M.dim_pos⟩))
  set W : ℝ := ∑ a, |w a| with hW
  have hw : ∀ a, |w a| ≤ W := fun a => Finset.single_le_sum (f := fun a => |w a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hb1 : ∀ y, |Y y| ≤ R * cwt (τ / 200) y := fun y => (hY y).trans (le_mul_of_one_le_right hR (one_le_cwt hτ y))
  have hb2 : ∀ y : CLeg M.dim, |Y y + w y.2| ≤ (R + W) * cwt (τ / 200) y := fun y =>
    ((abs_add_le _ _).trans (add_le_add (hY y) (hw _))).trans (le_mul_of_one_le_right (by positivity) (one_le_cwt hτ y))
  have key : ∀ t : ℝ, ((kFam L (planeCov fam s.h) V 2).ev fun y => t * (Y y + w y.2)).1 =
      ((kFam L (planeCov fam s.h) V 2).ev fun y => t * Y y).1 := fun t => by
    have h1 := alp_shift H hσ hB hr hV hl (Y := fun y => t * Y y)
      ⟨|t| * R, fun y => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hY y) (abs_nonneg t)⟩ fun a => t * w a
    rw [← h1]
    congr 2; funext y; ring
  have h0 := key 0
  have h1 := key 1
  have h2 := key 2
  rw [alp_kFam_split H hV hb2, alp_kFam_split H hV hb1] at h0 h1 h2
  linarith

set_option maxHeartbeats 800000 in
/-- **The trace of the affine form in one direction.** -/
theorem alp_trace_dir (H : TorCtx M T L fam spec τ) (hrates : SectionFourRates fam) (hσ : 0 < σ) (hB : 0 ≤ B) (hr : 0 < r)
    (hV : VertexOrders M T fam spec s τ B r V) (hl : s.l.IsInvariant T) (hP : AlpSame T H.six fam s.h s.l.P4) (i : Bool) :
    ∑ a : Fin M.dim, ((alpPart 2 (kFam L (planeCov fam s.h) V 2)).ev (alpDir i a)).1 =
      M.dim * ∑' rs : LatticeSite × LatticeSite, (sectionFourSource M T H.six fam s.h).coeff rs *
        ((alpCo i rs.1 : ℝ) * (alpCo i rs.2 : ℝ)) := by
  obtain ⟨C, c, hC, hc, hpar⟩ := alp_parts H hrates hσ hB hr hV hP
  obtain ⟨⟨B', hB'⟩, -⟩ := alp_kFam_facts H hV
  set P := kFam L (planeCov fam s.h) V 2 with hPdef
  have hρ : 0 < τ / 200 := by have := H.τ_pos; positivity
  obtain ⟨u, v, huv⟩ := alp_two_letters P
  set src := sectionFourSource M T H.six fam s.h with hsrc
  have hms : 0 ≤ fam.m_op / 2 / 2 := by have := fam.hm_op; positivity
  -- the two sides per site
  let G : ℕ → ℝ := fun n => ∑ a : Fin M.dim, ∑' k, alpCol P u v a k * alpKap (n + 1) (alpCo i (u k).1) (alpCo i (v k).1)
  let K : ℕ → ℝ := fun n => M.dim * ((∑' rs : LatticeSite × LatticeSite, src.coeff rs * alpKap (n + 1) (alpCo i rs.1) (alpCo i rs.2)) +
    ∑' rs : LatticeSite × LatticeSite, s.l.I2.coeff rs * ∑ o ∈ blockAnchorSites L (0, 0), alpPk fam s.h (n + 1) i o rs)
  have hG : Tendsto G atTop (𝓝 (∑ a : Fin M.dim, ((alpPart 2 P).ev (alpDir i a)).1)) := by
    refine tendsto_finsetSum _ fun a _ => ?_
    rw [alp_two_dir s.hA hρ hB' huv i a]
    exact alp_kap_tendsto (alp_col_dom s.hA hρ hB' huv i a)
  have hK : Tendsto K atTop (𝓝 (M.dim * ((∑' rs : LatticeSite × LatticeSite, src.coeff rs *
      ((alpCo i rs.1 : ℝ) * (alpCo i rs.2 : ℝ))) + 0))) :=
    ((alp_kap_tendsto (alp_raw_dom hms src i)).add (alp_comp_tendsto H.six fam s.h hσ.le s.l.I2 i)).const_mul _
  -- their difference is a winding error
  have hdiff : ∀ n : ℕ, |G n - K n| ≤ (2 * M.dim * C + 2 * C) * (((n + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-c * (n + 1 : ℕ))) := fun n => by
    set N : ℕ := n + 1 with hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.succ_pos n
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.succ_pos n
    obtain ⟨Q, hQ, h1, h2⟩ := hpar N
    -- one color and one field
    have h3 : ∀ (a : Fin M.dim) (j : Bool), |Q (alpMono (alpWave N i j) a) -
        ∑ O : TorusSite N, ((alpPart 2 P).ev (alpSee (alpMono (alpWave N i j) a) O)).1| ≤
          (N : ℝ) ^ 2 * (C * ((N : ℝ) ^ 2 * Real.exp (-c * N))) := fun a j => by
      have hb : ∀ x b, |(N : ℝ)⁻¹ * alpMono (alpWave N i j) a x b| ≤ 1 := fun x b => by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hN0), inv_mul_le_iff₀ hN0, mul_one]
        unfold alpMono; split_ifs
        · exact alpWave_le N i j x
        · rw [abs_zero]; exact hN0.le
      have h4 := (h1 _ hb).2
      rw [hQ] at h4
      have h5 : ∀ O : TorusSite N, ((alpPart 2 P).ev (alpSee (fun x b => (N : ℝ)⁻¹ * alpMono (alpWave N i j) a x b) O)).1 =
          (N : ℝ)⁻¹ ^ 2 * ((alpPart 2 P).ev (alpSee (alpMono (alpWave N i j) a) O)).1 := fun O =>
        congrArg Prod.fst (Fam.ev_smul_field (alpPart_homog 2 P) (N : ℝ)⁻¹ (alpSee (alpMono (alpWave N i j) a) O))
      simp only [h5] at h4
      rw [← Finset.mul_sum, ← mul_sub, abs_mul, abs_of_pos (by positivity), inv_pow, inv_mul_le_iff₀ (by positivity)] at h4
      exact h4
    -- the anchored values
    have h6 : ∀ a : Fin M.dim, ∑ j : Bool, ∑ O : TorusSite N, ((alpPart 2 P).ev (alpSee (alpMono (alpWave N i j) a) O)).1 =
        (N : ℝ) ^ 2 * ∑' k, alpCol P u v a k * alpKap N (alpCo i (u k).1) (alpCo i (v k).1) := fun a => by
      rw [Finset.sum_comm]
      have h7 : ∀ O : TorusSite N, ∑ j : Bool, ((alpPart 2 P).ev (alpSee (alpMono (alpWave N i j) a) O)).1 =
          ∑' k, alpCol P u v a k * alpKap N (alpCo i (u k).1) (alpCo i (v k).1) := fun O => by
        rw [← alp_two_wave s.hA hρ.le hB' huv N i a O]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h8 := alp_shift_two H hσ hB hr hV hl (Y := alpSee (alpMono (alpWave N i j) a) O) (R := N) (fun y => by
          unfold alpSee alpMono; split_ifs
          · exact alpWave_le N i j _
          · rw [abs_zero]; exact hN0.le) fun b => -alpMono (alpWave N i j) a O b
        rw [← h8]
        rfl
      rw [Finset.sum_congr rfl fun O _ => h7 O, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      congr 1
      simp [TorusSite, Fintype.card_prod, ZMod.card, sq]
    -- the mean of the step
    have h9 : ∀ j : Bool, |∑ a, Q (alpMono (alpWave N i j) a) - M.dim * (evalTorusQuadRaw N src (alpWave N i j) +
        evalTorusQuadComp (N * L) s.l.I2 (alpWaveP fam s.h N i j))| ≤ C * ((N : ℝ) ^ 4 * (N : ℝ) ^ 2 * Real.exp (-c * N)) := fun j =>
      h2 (alpWave N i j) N (alpWave_le N i j)
    have h10 : ∑ j : Bool, (evalTorusQuadRaw N src (alpWave N i j) + evalTorusQuadComp (N * L) s.l.I2 (alpWaveP fam s.h N i j)) =
        (N : ℝ) ^ 2 * ((∑' rs : LatticeSite × LatticeSite, src.coeff rs * alpKap N (alpCo i rs.1) (alpCo i rs.2)) +
          ∑' rs : LatticeSite × LatticeSite, s.l.I2.coeff rs * ∑ o ∈ blockAnchorSites L (0, 0), alpPk fam s.h N i o rs) := by
      rw [Finset.sum_add_distrib, alp_raw_wave hms src N i, alp_comp_wave H.six fam s.h hσ.le s.l.I2 N i, mul_add]
    set e : ℝ := (N : ℝ) ^ 4 * Real.exp (-c * N) with he
    have he0 : 0 ≤ e := by positivity
    have h11 : |∑ j : Bool, ∑ a, Q (alpMono (alpWave N i j) a) - (N : ℝ) ^ 2 * G n| ≤ (N : ℝ) ^ 2 * (2 * M.dim * C * e) := by
      have h12 : (N : ℝ) ^ 2 * G n = ∑ j : Bool, ∑ a : Fin M.dim, ∑ O : TorusSite N,
          ((alpPart 2 P).ev (alpSee (alpMono (alpWave N i j) a) O)).1 := by
        rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => (h6 a).symm
      rw [h12, ← Finset.sum_sub_distrib]
      simp only [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun a _ => h3 a j)).trans ?_)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      have h13 : (N : ℝ) ^ 2 * Real.exp (-c * N) ≤ e := by
        rw [he]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN1 (by norm_num)) (Real.exp_pos _).le
      have h14 := mul_le_mul_of_nonneg_left h13 (show 0 ≤ 2 * (M.dim : ℝ) * (N : ℝ) ^ 2 * C by positivity)
      push_cast
      nlinarith
    have h15 : |∑ j : Bool, ∑ a, Q (alpMono (alpWave N i j) a) - (N : ℝ) ^ 2 * K n| ≤ (N : ℝ) ^ 2 * (2 * C * e) := by
      have h16 : (N : ℝ) ^ 2 * K n = ∑ j : Bool, M.dim * (evalTorusQuadRaw N src (alpWave N i j) +
          evalTorusQuadComp (N * L) s.l.I2 (alpWaveP fam s.h N i j)) := by
        rw [← Finset.mul_sum, h10]; simp only [K]; ring
      rw [h16, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => h9 j).trans (le_of_eq ?_))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
      rw [he]; push_cast; ring
    have h17 : (N : ℝ) ^ 2 * |G n - K n| ≤ (N : ℝ) ^ 2 * ((2 * M.dim * C + 2 * C) * e) := by
      rw [← abs_of_nonneg (sq_nonneg (N : ℝ)), ← abs_mul, abs_of_nonneg (sq_nonneg (N : ℝ))]
      rw [abs_le] at h11 h15 ⊢
      constructor <;> nlinarith [h11.1, h11.2, h15.1, h15.2]
    exact le_of_mul_le_mul_left h17 (by positivity)
  have hzero : Tendsto (fun n : ℕ => (2 * M.dim * C + 2 * C) * (((n + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-c * (n + 1 : ℕ)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ 4 * Real.exp (-c * x)) atTop (𝓝 0) := by
      refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 c hc).congr fun x => ?_
      congr 1; exact_mod_cast Real.rpow_natCast x 4
    have h2 := (h1.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul (2 * M.dim * C + 2 * C)
    rw [mul_zero] at h2
    exact h2
  have h1 : Tendsto (fun n => G n - K n) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hdiff n) hzero
  have h2 := tendsto_nhds_unique h1 (hG.sub hK)
  rw [add_zero] at h2
  linarith

/-- **The trace of the affine form** is the number of colors times `α_h`. -/
theorem alp_trace (H : TorCtx M T L fam spec τ) (hrates : SectionFourRates fam) (hσ : 0 < σ) (hB : 0 ≤ B) (hr : 0 < r)
    (hV : VertexOrders M T fam spec s τ B r V) (hl : s.l.IsInvariant T) (hP : AlpSame T H.six fam s.h s.l.P4) :
    ∑ i : Bool, ∑ a : Fin M.dim, ((alpPart 2 (kFam L (planeCov fam s.h) V 2)).ev (alpDir i a)).1 =
      M.dim * sectionFourAlpha M T H.six fam s.h := by
  have hms : 0 ≤ fam.m_op / 2 / 2 := by have := fam.hm_op; positivity
  unfold sectionFourAlpha
  rw [alp_affine_split hms, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => alp_trace_dir H hrates hσ hB hr hV hl hP i

end Model

end PCMMassGap
