-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumLawPolCum30B
import Mathlib

/-!
# Section 3, the vacuum part: the polynomials of the vertices against the expansion of the logarithm

* `vacf_fullExp_coef`: the polynomials in `FullExp` are the connected expectations `expCoef`.
* `vacf_expCoef_eq`: `expCoef` as a sum over orders and over all anchors of the torus.
* `vacf_near_sum`: a sum over all anchors with exponential decay is a sum over the near anchors up to `exp(-c R')`.
* `vacx_pol_full_proof`: the connected expectations of the polynomials under the complete law are the expansion of
  `anchorLog`, up to orders five and higher and anchors outside of the ball.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical Filter

variable {M : PCMGroupRep} {σ : ℝ}

/-! ### 1. The coefficients of the expansion -/

/-- The polynomials in `FullExp` are the connected expectations of the coefficient families. -/
lemma vacf_fullExp_coef (𝒟 : VacData M σ) {m : ℕ} [NeZero m] {τ β B r : ℝ}
    (H : TorCtx M 𝒟.T 𝒟.L 𝒟.fam 𝒟.spec τ) (hσ : 0 ≤ σ) {s : DI M 𝒟.L σ β} (hsh : s.h = 𝒟.h) (hsl : s.l = 𝒟.lists)
    (hB : 0 ≤ B) (hr : 0 < r) {V : Fin 4 → Fam (Leg M.dim)} (hV : VertexOrders M 𝒟.T 𝒟.fam 𝒟.spec s τ B r V)
    {c : Fin 5 → MvPolynomial (TorusSite m × Fin M.dim) ℝ} (hc : 𝒟.FullExp m c) (Y : TorusSite m → Fin M.dim → ℝ)
    (k : Fin 5) : ((c k).eval fun p => Y p.1 p.2) =
      if (k : ℕ) = 0 then 0 else expCoef (𝒟.full.law m) (vCo (L := 𝒟.L) V Y) (wCo (L := 𝒟.L) V Y) k := by
  set R₀ : ℝ := 1 + ∑ q : TorusSite m × Fin M.dim, |Y q.1 q.2| with hR₀
  have hR₀1 : 1 ≤ R₀ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hY : ∀ x a, |Y x a| ≤ R₀ := fun x a => by
    have h1 := Finset.single_le_sum (f := fun q : TorusSite m × Fin M.dim => |Y q.1 q.2|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (x, a))
    dsimp only at h1
    linarith
  obtain ⟨r₀, hr₀, hexp⟩ := anchorLog_expansion (β := β) H.toStepCtx hσ H.hhist H.proj (by linarith : 0 < R₀) hB hr
  obtain ⟨r₀', hr₀', hc'⟩ := hc.2 Y
  have hr₁ : 0 < min r₀ r₀' := lt_min hr₀ hr₀'
  obtain ⟨C', g₁, hC', hg₁, hbd⟩ := hexp s V hV _ hr₁ (min_le_left _ _) m
  have hfull : fullModel 𝒟.T 𝒟.fam 𝒟.spec s.h s.l = 𝒟.full := by rw [hsh, hsl]; rfl
  rw [hfull] at hbd
  set E : ℕ → ℝ := expCoef (𝒟.full.law m) (vCo (L := 𝒟.L) V Y) (wCo (L := 𝒟.L) V Y) with hE
  have hbig : (fun g : ℝ => 𝒟.full.anchorLog m (min r₀ r₀') g Y -
      ∑ k : Fin 5, (if (k : ℕ) = 0 then 0 else E k) * g ^ (k : ℕ))
        =O[nhdsWithin 0 (Set.Ioi 0)] fun g : ℝ => g ^ 5 := by
    refine Asymptotics.IsBigO.of_bound C' ?_
    have hz : Tendsto (fun g : ℝ => g) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    filter_upwards [eventually_mem_nhdsWithin, hz.eventually (gt_mem_nhds hg₁)] with g hg hg1
    have hg0 : 0 < g := hg
    have h1 := hbd Y hY g hg0 hg1.le
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    refine le_trans (le_of_eq ?_) h1
    congr 2
    rw [show Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide, Fin.sum_univ_five]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    have e0 : ((0 : Fin 5) : ℕ) = 0 := rfl
    have e1 : ((1 : Fin 5) : ℕ) = 1 := rfl
    have e2 : ((2 : Fin 5) : ℕ) = 2 := rfl
    have e3 : ((3 : Fin 5) : ℕ) = 3 := rfl
    have e4 : ((4 : Fin 5) : ℕ) = 4 := rfl
    rw [e0, e1, e2, e3, e4, ite_eq_left rfl, ite_eq_right (by norm_num), ite_eq_right (by norm_num),
      ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
    ring
  have h2 : ExpandsTo (fun g => 𝒟.full.anchorLog m (min r₀ r₀') g Y) fun k => if (k : ℕ) = 0 then 0 else E k :=
    hbig.trans_isLittleO (Asymptotics.isLittleO_pow_pow (by norm_num : 4 < 5) |>.mono nhdsWithin_le_nhds)
  exact congrFun ((hc' _ hr₁ (min_le_right _ _)).unique h2) k

/-- The coefficients as sums over the orders and over all anchors. -/
lemma vacf_expCoef_eq (𝒟 : VacData M σ) {m : ℕ} [NeZero m] {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    {spec : GroupObsSpec M 𝒟.L} {τ β B r : ℝ} (hτ : 0 ≤ τ) (hL : 6 ≤ 𝒟.L)
    (hhist : 𝒟.fam.C_hist / (𝒟.fam.m_op ^ 2 * (𝒟.L : ℝ)) ≤ 1 / 1350) (hB : 0 ≤ B) {s : DI M 𝒟.L σ β}
    {V : Fin 4 → Fam (Leg M.dim)} (hV : VertexOrders M T 𝒟.fam spec s τ B r V) (hcount : ∀ j, Countable (V j).ι)
    {Y : TorusSite m → Fin M.dim → ℝ} (hY : ∀ x a, |Y x a| ≤ 1) (k : ℕ) :
    expCoef (𝒟.full.law m) (vCo (L := 𝒟.L) V Y) (wCo (L := 𝒟.L) V Y) k =
      ∑ n ∈ Finset.range 4, pickWt n * ∑ js : Fin (n + 1) → Fin 4, if pickOrd js = k then
        ∑ O : Fin n → TorusSite m, vacq_exp (torusC 𝒟.fam 𝒟.h m) V Y js (fun t => cen (O t)) else 0 := by
  unfold expCoef
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold pickWt
  congr 1
  refine Finset.sum_congr rfl fun js _ => ?_
  split_ifs
  · rw [vacq_law_full]
    exact cexp_pick hτ hV.bd hcount hL hhist hB 𝒟.h m zero_le_one hY js
  · rfl

lemma vacf_pickOrd_pos {n : ℕ} (js : Fin (n + 1) → Fin 4) : 1 ≤ pickOrd js := by
  unfold pickOrd
  refine le_trans ?_ (Finset.single_le_sum (f := fun t => (js t : ℕ) + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0))
  omega

/-- Reordering of the sum over the powers of the coupling. -/
lemma vacf_reorder (w : ℕ → ℝ) (X : ∀ n : ℕ, (Fin (n + 1) → Fin 4) → ℝ) (g : ℝ) :
    ∑ k : Fin 5, (if (k : ℕ) = 0 then 0 else ∑ n ∈ Finset.range 4, w n *
      ∑ js : Fin (n + 1) → Fin 4, if pickOrd js = (k : ℕ) then X n js else 0) * g ^ (k : ℕ) =
      ∑ n ∈ Finset.range 4, w n * ∑ js : Fin (n + 1) → Fin 4, if pickOrd js ≤ 4 then g ^ pickOrd js * X n js else 0 := by
  have h1 : ∀ k : Fin 5, (if (k : ℕ) = 0 then 0 else ∑ n ∈ Finset.range 4, w n *
      ∑ js : Fin (n + 1) → Fin 4, if pickOrd js = (k : ℕ) then X n js else 0) * g ^ (k : ℕ) =
      ∑ n ∈ Finset.range 4, w n * ∑ js : Fin (n + 1) → Fin 4,
        if pickOrd js = (k : ℕ) then g ^ pickOrd js * X n js else 0 := fun k => by
    split_ifs with hk
    · rw [zero_mul]
      refine (Finset.sum_eq_zero fun n _ => ?_).symm
      rw [Finset.sum_eq_zero fun js _ => ?_, mul_zero]
      have := vacf_pickOrd_pos js
      exact ite_eq_right (by omega)
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun js _ => ?_
      split_ifs with h
      · rw [h, mul_comm]
      · rw [zero_mul]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun js _ => ?_
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨pickOrd js, by omega⟩ : Fin 5)]
    · exact ite_eq_left rfl
    · intro b _ hb
      exact ite_eq_right fun h2 => hb (Fin.ext h2.symm)
    · intro h2; exact absurd (Finset.mem_univ _) h2
  · exact Finset.sum_eq_zero fun k _ => ite_eq_right (by have := k.2; omega)

/-! ### 2. Sums over the anchors -/

/-- Anchors that are not near have a distance of at least `8 R'`. -/
lemma vacf_far (𝒟 : VacData M σ) {m : ℕ} [NeZero m] {O : TorusSite m} (hO : O ∉ 𝒟.nearTor m) :
    8 * (𝒟.R' : ℝ) ≤ latDist (cen O) 0 := by
  have h1 : cen O ∉ latticeBall (8 * 𝒟.R') := fun h => hO (Finset.mem_image.mpr ⟨cen O, h, projTorus_cen O⟩)
  rw [mem_latticeBall_iff, not_le] at h1
  unfold latDist
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero]
  have h2 : ((8 * 𝒟.R' : ℕ) : ℤ) ≤ |(cen O).1| + |(cen O).2| := h1.le
  have h3 : (((8 * 𝒟.R' : ℕ) : ℤ) : ℝ) ≤ ((|(cen O).1| + |(cen O).2| : ℤ) : ℝ) := by exact_mod_cast h2
  refine le_trans (le_of_eq ?_) h3
  push_cast; ring

/-- Exponential weights of several anchors on a torus. -/
lemma vacf_exp_sum {κ : ℝ} (hκ : 0 < κ) : ∃ G : ℝ, 1 ≤ G ∧ ∀ (n m : ℕ) [NeZero m],
    ∑ O : Fin n → TorusSite m, Real.exp (-κ * ∑ t, latDist (cen (O t)) 0) ≤ G ^ n := by
  obtain ⟨G, hG, h⟩ := exists_lattice_exp_bound hκ
  refine ⟨G, hG, fun n m _ => ?_⟩
  have h1 : ∑ z : TorusSite m, Real.exp (-κ * latDist (cen z) 0) ≤ G := by
    have h2 := h 0 (Finset.univ.image (cen (m := m)))
    rw [Finset.sum_image fun a _ b _ hab => cen_injective hab] at h2
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_)) h2
    rw [latDist_symm_oc]
  have h3 : ∑ O : Fin n → TorusSite m, Real.exp (-κ * ∑ t, latDist (cen (O t)) 0) =
      (∑ z : TorusSite m, Real.exp (-κ * latDist (cen z) 0)) ^ n := by
    rw [Fintype.sum_pow]
    refine Finset.sum_congr rfl fun O _ => ?_
    rw [Finset.mul_sum, Real.exp_sum]
  rw [h3]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) h1 n

/-- **Near anchors.** A function of the anchors with exponential decay is summable uniformly in the period, and the
anchors that are not near give an exponentially small part. -/
lemma vacf_near_sum (𝒟 : VacData M σ) {n m : ℕ} [NeZero m] {κ G C : ℝ} (hκ : 0 ≤ κ)
    (hG : ∑ O : Fin n → TorusSite m, Real.exp (-κ * ∑ t, latDist (cen (O t)) 0) ≤ G ^ n) (hC : 0 ≤ C)
    {e : (Fin n → TorusSite m) → ℝ} (he : ∀ O, |e O| ≤ C * Real.exp (-(2 * κ) * ∑ t, latDist (cen (O t)) 0)) :
    |∑ O ∈ Fintype.piFinset fun _ : Fin n => 𝒟.nearTor m, e O| ≤ C * G ^ n ∧
      |∑ O ∈ Fintype.piFinset (fun _ : Fin n => 𝒟.nearTor m), e O - ∑ O, e O| ≤
        C * G ^ n * Real.exp (-(8 * κ * 𝒟.R')) := by
  have hd : ∀ O : Fin n → TorusSite m, 0 ≤ ∑ t, latDist (cen (O t)) 0 := fun O =>
    Finset.sum_nonneg fun t _ => latDist_nonneg_oc _ _
  have hf : ∀ O : Fin n → TorusSite m, 0 ≤ Real.exp (-κ * ∑ t, latDist (cen (O t)) 0) := fun O => (Real.exp_pos _).le
  constructor
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ O ∈ Fintype.piFinset fun _ : Fin n => 𝒟.nearTor m,
            C * Real.exp (-κ * ∑ t, latDist (cen (O t)) 0) := Finset.sum_le_sum fun O _ => (he O).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hκ (hd O)])) hC)
      _ ≤ ∑ O : Fin n → TorusSite m, C * Real.exp (-κ * ∑ t, latDist (cen (O t)) 0) :=
          Finset.sum_le_univ_sum_of_nonneg fun O => mul_nonneg hC (hf O)
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hG hC
  · have h1 : ∑ O ∈ Fintype.piFinset (fun _ : Fin n => 𝒟.nearTor m), e O - ∑ O, e O =
        -∑ O ∈ (Fintype.piFinset fun _ : Fin n => 𝒟.nearTor m)ᶜ, e O := by
      rw [← Finset.sum_add_sum_compl (Fintype.piFinset fun _ : Fin n => 𝒟.nearTor m) e]; ring
    rw [h1, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ O ∈ (Fintype.piFinset fun _ : Fin n => 𝒟.nearTor m)ᶜ,
            C * Real.exp (-(8 * κ * 𝒟.R')) * Real.exp (-κ * ∑ t, latDist (cen (O t)) 0) :=
          Finset.sum_le_sum fun O hO => by
            refine (he O).trans ?_
            rw [mul_assoc C, ← Real.exp_add]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
            rw [Finset.mem_compl, Fintype.mem_piFinset, not_forall] at hO
            obtain ⟨t, ht⟩ := hO
            have h2 : 8 * (𝒟.R' : ℝ) ≤ ∑ t, latDist (cen (O t)) 0 := (vacf_far 𝒟 ht).trans
              (Finset.single_le_sum (f := fun t => latDist (cen (O t)) 0) (fun t _ => latDist_nonneg_oc _ _)
                (Finset.mem_univ t))
            have h3 := mul_le_mul_of_nonneg_left h2 hκ
            linarith
      _ ≤ ∑ O : Fin n → TorusSite m,
            C * Real.exp (-(8 * κ * 𝒟.R')) * Real.exp (-κ * ∑ t, latDist (cen (O t)) 0) :=
          Finset.sum_le_univ_sum_of_nonneg fun O => mul_nonneg (by positivity) (hf O)
      _ ≤ C * Real.exp (-(8 * κ * 𝒟.R')) * G ^ n := by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hG (by positivity)
      _ = _ := by ring

/-! ### 3. The comparison -/

/-- The part of one choice of orders. -/
lemma vacf_one (𝒟 : VacData M σ) (hN : 𝒟.Nums) {n m : ℕ} [NeZero m] {κ G C : ℝ} (hκ : 0 ≤ κ) (hG0 : 0 ≤ G)
    (hG : ∑ O : Fin n → TorusSite m, Real.exp (-κ * ∑ t, latDist (cen (O t)) 0) ≤ G ^ n) (hC : 0 ≤ C)
    {e : (Fin n → TorusSite m) → ℝ} (he : ∀ O, |e O| ≤ C * Real.exp (-(2 * κ) * ∑ t, latDist (cen (O t)) 0)) (q : ℕ) :
    |𝒟.g ^ q * ∑ O ∈ Fintype.piFinset (fun _ : Fin n => 𝒟.nearTor m), e O -
      (if q ≤ 4 then 𝒟.g ^ q * ∑ O, e O else 0)| ≤
        C * G ^ n * (𝒟.g ^ 5 + Real.exp (-(8 * κ * 𝒟.R'))) := by
  obtain ⟨h1, h2⟩ := vacf_near_sum 𝒟 hκ hG hC he
  have hg0 := vacq_g_nonneg (𝒟 := 𝒟)
  have hg1 := vacq_g_le_one hN
  have hK : 0 ≤ C * G ^ n := by positivity
  have h3 : 0 ≤ C * G ^ n * 𝒟.g ^ 5 := by positivity
  have h4 : 0 ≤ C * G ^ n * Real.exp (-(8 * κ * 𝒟.R')) := by positivity
  rw [mul_add]
  split_ifs with hq
  · rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hg0 _)]
    have h5 := (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (n := q) hg0 hg1)).trans h2
    linarith
  · rw [sub_zero, abs_mul, abs_of_nonneg (pow_nonneg hg0 _)]
    have h5 : 𝒟.g ^ q ≤ 𝒟.g ^ 5 := pow_le_pow_of_le_one hg0 hg1 (by omega)
    have h6 := mul_le_mul h5 h1 (abs_nonneg _) (pow_nonneg hg0 5)
    linarith

/-- The coefficient families may be replaced by the families without vanishing coefficients. -/
lemma vacf_pol_core (𝒟 : VacData M σ) (m : ℕ) [NeZero m] (V : Fin 4 → Fam (Leg M.dim)) :
    𝒟.polAt m V = 𝒟.polAt m fun j => (V j).core := by
  funext y O Z
  unfold VacData.polAt
  simp only [Fam.core_ev]

/-- **The polynomials against the expansion.** The connected expectations of the polynomials under the complete law are the
expansion of `anchorLog` up to anchors outside of the ball and orders five and higher. -/
theorem vacx_pol_full_proof (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (K : O4Consts)
    (d0 : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    CoefRegime M hM T K d0 σ fun 𝒟 V => ∃ m₁ : ℕ, ∀ (m : ℕ) [NeZero m], m₁ ≤ m → ∀ c, 𝒟.FullExp m c →
      JetLe 𝒟.jetDom 𝒟.quarter fun y =>
        𝒟.cumAt m (𝒟.full.law m) (𝒟.polAt m V y) -
          ∑ k : Fin 5, (c k).eval (𝒟.extTor m y) * 𝒟.g ^ (k : ℕ) := by
  obtain ⟨Cj, hCj, hjet⟩ := vacx_poly_jet 24
  refine ⟨0, fun fr hfr β hβ τ B r H hB hr hr1 hτσ => ⟨0, fun Cadm P hP => ?_⟩⟩
  have hτ := H.τ_pos
  obtain ⟨Kt, hKt, htor⟩ := H.tor
  choose Kd hKd hdec using fun n : ℕ => vacq_exp_decay n hKt hτ.le
  obtain ⟨G, hG1, hG⟩ := vacf_exp_sum (show 0 < τ / 32 by positivity)
  have hG0 : 0 ≤ G := zero_le_one.trans hG1
  set CN : ℝ := ∑ n ∈ Finset.range 4, 4 ^ (n + 1) * (Kd n * B ^ (n + 1) * G ^ n) with hCN
  have hCN0 : 0 ≤ CN := Finset.sum_nonneg fun n _ => by have := hKd n; positivity
  filter_upwards [nums_of_frame hfr hβ Cadm hP, vacq_exp_small (show 0 < τ / 4 by positivity) (5 / 2),
    vacq_size (M := M) (σ := σ) (Cj * CN * 9) P, eventually_gt_atTop 0]
    with H' h1 h3 h4 hH0 h b lists lists' al ka hD V hV
  set 𝒟 := fr.data Cadm P H' h b lists lists' al ka with h𝒟
  have hN : 𝒟.Nums := h1 h b lists lists' al ka hD
  obtain ⟨s, hsh, hsl, hVs⟩ := hV
  obtain ⟨hVc, hcount⟩ := hVs.core hτ.le
  set W : Fin 4 → Fam (Leg M.dim) := fun j => (V j).core with hW
  refine ⟨0, fun m _ _ c hc => ?_⟩
  have hQt : IsPrec (vacq_col M.dim (torusC 𝒟.fam 𝒟.h m)) _ (holePrecLowerConst 𝒟.L) :=
    isPrec_colorCov H.six fr.fam H.hhist h m M.dim
  have hcov : ∀ x y : TorusSite (m * 𝒟.L), |torusC 𝒟.fam 𝒟.h m x y| ≤
      Kt * Real.exp (-τ * (torusL1Dist (m * 𝒟.L) x y / 𝒟.L)) := fun x y => by
    refine (htor h m x y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith))
    have hd : 0 ≤ torusL1Dist (m * 𝒟.L) x y / 𝒟.L := div_nonneg (torusL1Dist_nonneg _ _ _) (Nat.cast_nonneg _)
    change -(8 * τ) * (torusL1Dist (m * 𝒟.L) x y / 𝒟.L) ≤ -τ * (torusL1Dist (m * 𝒟.L) x y / 𝒟.L)
    nlinarith [mul_nonneg hτ.le hd]
  have hcoef : ∀ (y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ) (k : Fin 5), (c k).eval (𝒟.extTor m y) =
      if (k : ℕ) = 0 then 0 else
        expCoef (𝒟.full.law m) (vCo (L := 𝒟.L) W (𝒟.torY m y)) (wCo (L := 𝒟.L) W (𝒟.torY m y)) k := fun y k =>
    vacf_fullExp_coef 𝒟 H hσ.le hsh hsl hB hr hVc hc (𝒟.torY m y) k
  simp only [vacf_pol_core 𝒟 m V]
  obtain ⟨p, hp1, hp2⟩ := vacq_cumAt_poly 𝒟 hτ.le hVc (μ := 𝒟.full.law m) (by
    rw [vacq_law_full]; exact vacq_integrable_mprod hQt)
  obtain ⟨q, hq1, hq2⟩ := vacq_subst 𝒟 (∑ k : Fin 5, c k * MvPolynomial.C (𝒟.g ^ (k : ℕ)))
  have hq3 : q.totalDegree ≤ 24 := hq1.trans (MvPolynomial.totalDegree_finsetSum_le fun k _ =>
    (MvPolynomial.totalDegree_mul _ _).trans (by
      rw [MvPolynomial.totalDegree_C, add_zero]; exact (hc.1 k).trans (by norm_num)))
  have hq4 : ∀ y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ, (q.eval fun i => y i.1 i.2) =
      ∑ k : Fin 5, (c k).eval (𝒟.extTor m y) * 𝒟.g ^ (k : ℕ) := fun y => by
    rw [hq2, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_mul, MvPolynomial.eval_C]
  set ω : ℝ := 𝒟.g ^ 5 + Real.exp (-(8 * (τ / 32) * 𝒟.R')) with hω
  have hg0 := vacq_g_nonneg (𝒟 := 𝒟)
  have hω0 : 0 ≤ ω := by positivity
  refine vacq_jet 𝒟 (N := 24) (C := Cj) hjet (p := p - q)
    ((MvPolynomial.totalDegree_sub _ _).trans (max_le hp1 hq3))
    (η := CN * ω) (by positivity) (vacq_jetRad hN) (fun y hy => ?_) ?_
    fun y => by rw [map_sub, hp2, hq4]
  · have hY := vacq_torY_le (m := m) 𝒟 zero_le_one hy
    rw [map_sub, hp2, hq4]
    simp only [hcoef y]
    rw [vacq_law_full, vacq_cumAt_eq 𝒟 hτ.le hVc hcount hB hQt hy, ← vacq_law_full]
    simp only [vacf_expCoef_eq 𝒟 hτ.le H.six H.hhist hB hVc hcount hY]
    rw [vacf_reorder, ← Finset.sum_sub_distrib, hCN, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    have hn3 : n ≤ 3 := by have := Finset.mem_range.mp hn; omega
    have hKn := hKd n
    rw [← mul_sub, abs_mul, Finset.sum_comm, ← Finset.sum_sub_distrib]
    have hone : ∀ js : Fin (n + 1) → Fin 4,
        |∑ O ∈ Fintype.piFinset fun _ : Fin n => 𝒟.nearTor m, 𝒟.g ^ pickOrd js *
            vacq_exp (torusC 𝒟.fam 𝒟.h m) W (𝒟.torY m y) js (fun t => cen (O t)) -
          (if pickOrd js ≤ 4 then 𝒟.g ^ pickOrd js * ∑ O : Fin n → TorusSite m,
            vacq_exp (torusC 𝒟.fam 𝒟.h m) W (𝒟.torY m y) js (fun t => cen (O t)) else 0)| ≤
          Kd n * B ^ (n + 1) * G ^ n * ω := fun js => by
      rw [← Finset.mul_sum]
      refine vacf_one 𝒟 hN (by positivity) hG0 (hG n m) (by positivity) (fun O => ?_) (pickOrd js)
      have h5 := hdec n le_rfl hVc hcount hB hQt hcov hY js O
      have hd : 0 ≤ ∑ t, latDist (cen (O t)) 0 := Finset.sum_nonneg fun t _ => latDist_nonneg_oc _ _
      have h6 : 2 * (τ / 32) ≤ τ / ((n : ℝ) + 1) ^ 2 := by
        have h7 : ((n : ℝ) + 1) ^ 2 ≤ 16 := by
          have h8 : (n : ℝ) ≤ 3 := by exact_mod_cast hn3
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        calc 2 * (τ / 32) = τ / 16 := by ring
          _ ≤ _ := div_le_div_of_nonneg_left hτ.le (by positivity) h7
      have h9 : Real.exp (-(τ / ((n : ℝ) + 1) ^ 2) * ∑ t, latDist (cen (O t)) 0) ≤
          Real.exp (-(2 * (τ / 32)) * ∑ t, latDist (cen (O t)) 0) := Real.exp_le_exp.mpr (by
        have := mul_le_mul_of_nonneg_right h6 hd; linarith)
      calc _ ≤ _ := h5
        _ = Kd n * B ^ (n + 1) * Real.exp (-(τ / ((n : ℝ) + 1) ^ 2) * ∑ t, latDist (cen (O t)) 0) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h9 (by positivity)
    calc _ ≤ 1 * ∑ _js : Fin (n + 1) → Fin 4, Kd n * B ^ (n + 1) * G ^ n * ω :=
          mul_le_mul (abs_pickWt_le n) ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun js _ => hone js))
            (abs_nonneg _) zero_le_one
      _ = _ := by simp; ring
  · have h5 := h4 𝒟 rfl rfl hN
    have h6 : ω ≤ 9 * H' ^ (-(5 / 2) : ℝ) := by
      have h7 := vacq_g_five hN
      have h8 : Real.exp (-(8 * (τ / 32) * 𝒟.R')) ≤ H' ^ (-(5 / 2) : ℝ) := by
        refine le_trans (le_of_eq ?_) h3
        congr 2
        change 8 * (τ / 32) * (levelRad H' : ℝ) = _
        ring
      change 𝒟.g ^ 5 ≤ 8 * H' ^ (-(5 / 2) : ℝ) at h7
      rw [hω]; linarith
    have hj := vacq_jetRad hN
    have hR : (1 : ℝ) ≤ (𝒟.R' : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hN.one_le_R')
    have h9 : 0 ≤ Cj * 𝒟.jetRad ^ 24 * CN := by positivity
    have hHp : 0 ≤ H' ^ (-(5 / 2) : ℝ) := by positivity
    calc Cj * 𝒟.jetRad ^ 24 * (CN * ω) = Cj * 𝒟.jetRad ^ 24 * CN * ω := by ring
      _ ≤ Cj * 𝒟.jetRad ^ 24 * CN * (9 * H' ^ (-(5 / 2) : ℝ)) := mul_le_mul_of_nonneg_left h6 h9
      _ = Cj * 𝒟.jetRad ^ 24 * CN * 9 * H' ^ (-(5 / 2) : ℝ) * 1 := by ring
      _ ≤ Cj * 𝒟.jetRad ^ 24 * CN * 9 * H' ^ (-(5 / 2) : ℝ) * (𝒟.R' : ℝ) ^ 6 :=
          mul_le_mul_of_nonneg_left hR (by positivity)
      _ = Cj * CN * 9 * (𝒟.jetRad ^ 24 * (𝒟.R' : ℝ) ^ 6) * H' ^ (-(5 / 2) : ℝ) := by ring
      _ ≤ _ := h5

end PCMMassGap
