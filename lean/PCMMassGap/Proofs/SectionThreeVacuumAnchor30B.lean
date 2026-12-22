-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumFamily30B
public import PCMMassGap.Proofs.SectionThreeVacuumMarked30B
public import PCMMassGap.Proofs.SectionThreeVacuumBall30B
import Mathlib

/-!
# Section 3, the vacuum part: the connected sums with at most four letters, anchor by anchor

* `VacData.partMaj_hit`: size of the parts of one anchor.
* `VacData.latMark`: the part of the anchor `0` with a given union, as a function on `ℤ²`.
* `VacData.sum_lowAt`: on every large torus the sum over all unions is a sum over subsets of the ball.
* `lowAnchor_exact`: properties of `lowAnchor`.
* `low_split`: the sum over all good unions, anchor by anchor.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical Filter

/-! ### 1. Size of the parts of one anchor -/

lemma clusG_abs_mono {S : Type*} [DecidableEq S] {N N' : Finset S → ℕ → ℝ} (h0 : ∀ X s, 0 ≤ N X s)
    (h : ∀ X s, N X s ≤ N' X s) (Y : Finset S) (s : ℕ) : clusG 1 absCoef N Y s ≤ clusG 1 absCoef N' Y s :=
  Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
    (prod_le_prod_nonneg _ (fun _ _ => h0 _ _) fun _ _ => h _ _) (absCoef_nonneg _ _)

lemma FamC8.abs_le {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {S Ω : Type*}
    {dist : S → ℝ} {t K : ℝ} {dom : Set (S → M.G)} {f : Ω → (S → M.G) → ℝ} (h : FamC8 M T dist t dom f K)
    {q : S → M.G} (hq : q ∈ dom) (ω : Ω) : |f ω q| ≤ K := by
  have h1 := (h 0 (fun i => i.elim0) (fun i => i.elim0) q hq).2 (Nat.zero_le 8) ω 0 (Nat.zero_le 8)
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
  rwa [show moveCfg M T (fun i : Fin 0 => i.elim0) 0 q = q from moveCfg_zero _ q] at h1

lemma nat_le_exp {s : ℕ} {C : ℝ} (hC : 1 ≤ C) (hs : 1 ≤ s) : (s : ℝ) ≤ Real.exp (-C) * Real.exp (C * s) := by
  rw [← Real.exp_add]
  have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h2 := Real.add_one_le_exp ((s : ℝ) - 1)
  have h3 : (s : ℝ) - 1 ≤ -C + C * s := by nlinarith
  linarith [Real.exp_le_exp.mpr h3]

namespace VacData

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : VacData M σ}

variable (𝒟) in
/-- The numerical facts for the parts of one anchor. -/
structure LowNums : Prop where
  fam : 𝒟.FamNums
  site : siteConst 𝒟.R' * 𝒟.H' ^ (-(1 / 100 : ℝ)) ≤ 1
  one_le : 1 ≤ 𝒟.clusExp
  total : Real.exp (-𝒟.clusExp) * (8 ^ 8 * (17 * (𝒟.R' : ℝ)) ^ 64 * 𝒟.H' ^ (-(1 / 100 : ℝ))) ≤ 𝒟.H' ^ (-(2 / 5 : ℝ))

/-- Majorant of the part with union `Y`. -/
noncomputable def partMaj (𝒟 : VacData M σ) (m : ℕ) [NeZero m] (Y : Finset (TorusSite m)) : ℝ :=
  lowMaj (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') (20 * 𝒟.H' ^ (-(19 / 40 : ℝ))) Y

lemma partMaj_nonneg (hN : 𝒟.FamNums) (m : ℕ) [NeZero m] (Y : Finset (TorusSite m)) : 0 ≤ 𝒟.partMaj m Y := by
  have hκ := hN.kap_pos
  unfold partMaj lowMaj
  exact Finset.sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _) (clusG_nonneg (fun X s =>
    mul_nonneg (Nat.cast_nonneg _) (by positivity)) _ _)

lemma FamNums.le_letNorm (hN : 𝒟.FamNums) : 20 * 𝒟.H' ^ (-(19 / 40 : ℝ)) ≤ 𝒟.letNorm := by
  unfold letNorm
  refine mul_le_mul_of_nonneg_right ?_ hN.kap_pos.le
  have hR : (1 : ℝ) ≤ 𝒟.R' := by exact_mod_cast hN.one_le_R'
  have h1 : (1 : ℝ) ≤ (17 * (𝒟.R' : ℝ)) ^ 64 := one_le_pow₀ (by linarith)
  have h2 : (1 : ℝ) ≤ Real.exp 64 := Real.one_le_exp (by norm_num)
  calc (20 : ℝ) ≤ 1 * (1 * 256 * 241920) := by norm_num
    _ ≤ (17 * (𝒟.R' : ℝ)) ^ 64 * (Real.exp 64 * 256 * 241920) := by gcongr

/-- **All parts through one site are small together.** -/
theorem partMaj_hit (G_kp : KoteckyPreissFacts) (hL : 𝒟.LowNums) {m : ℕ} [NeZero m] (hm : 4 ≤ m) (x : TorusSite m)
    (Λ : Finset (Finset (TorusSite m))) :
    ∑ Y ∈ Λ.filter (fun Y => x ∈ Y), 𝒟.partMaj m Y ≤ 𝒟.H' ^ (-(2 / 5 : ℝ)) := by
  have hN := hL.fam
  have hH0 : 0 < 𝒟.H' := by linarith [hN.one_le_H']
  set N := famMaj (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') 𝒟.letNorm with hNdef
  have hN0 : ∀ X s, 0 ≤ N X s := fun X s => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hN.letNorm_nonneg _)
  have hshape : ∀ X s, N X s ≠ 0 → 1 ≤ s ∧ X.Nonempty ∧ TorConn m X ∧ TorusRecord m 𝒟.R' X s := fun X s h => by
    have h1 : (famsOf (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') s X).card ≠ 0 := by
      exact_mod_cast left_ne_zero_of_mul h
    obtain ⟨A, hA⟩ := Finset.card_ne_zero.mp h1
    exact famsOf_shape hm hA
  have hok : PolyOk (siteConst 𝒟.R') N := fun X s h => by
    obtain ⟨h1, h2, -, h3⟩ := hshape X s h
    refine ⟨h2, h1, ?_⟩
    have h6 : (X.card : ℝ) ≤ ((s * (16 * 𝒟.R' + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h3.card_le
    unfold siteConst; push_cast at h6 ⊢; linarith
  have hgain : PolyHit (𝒟.clusExp + 71) (𝒟.H' ^ (-(1 / 100 : ℝ))) N := by
    intro y Λ
    have h1 := mul_le_mul_of_nonneg_left (actT_hit hN m y Λ) (Real.rpow_nonneg hH0.le (-(1 / 100 : ℝ)))
    rw [mul_one] at h1
    refine le_trans ?_ h1
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases h5 : N p.1 p.2 = 0
    · change _ * N p.1 p.2 ≤ _ * (_ * N p.1 p.2)
      rw [h5, mul_zero, mul_zero, mul_zero]
    · change _ * N p.1 p.2 ≤ _ * (_ * N p.1 p.2)
      rw [← mul_assoc, ← exp_log_mul hH0, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hN0 _ _)
      have h6 : (1 : ℝ) ≤ p.2 := by exact_mod_cast (hshape _ _ h5).1
      have h7 : 𝒟.bigExp = 𝒟.clusExp + 71 + 1 / 100 * Real.log 𝒟.H' := by unfold bigExp clusExp; ring
      have h8 := Real.log_nonneg hN.one_le_H'
      rw [h7]; nlinarith
  have hhit := clus_smooth_hit G_kp hN.one_le_R' (Real.rpow_nonneg hH0.le _) hL.site hN0 hok hgain x
    (Λ ×ˢ Finset.range 5)
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left hhit (Real.exp_pos (-𝒟.clusExp)).le) hL.total)
  have h9 : (Λ ×ˢ Finset.range 5).filter (fun p : Finset (TorusSite m) × ℕ => x ∈ p.1) =
      (Λ.filter fun Y => x ∈ Y) ×ˢ Finset.range 5 := by
    ext p; simp only [Finset.mem_filter, Finset.mem_product]; tauto
  rw [h9, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_le_sum fun Y _ => ?_
  unfold partMaj lowMaj
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  dsimp only
  have hc0 : 0 ≤ clusG 1 absCoef (fun X s => 256 * N X s) Y s :=
    clusG_nonneg (fun X s => mul_nonneg (by norm_num) (hN0 X s)) _ _
  have hκ := hN.kap_pos
  have hc : clusG 1 absCoef (famMaj (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') (20 * 𝒟.H' ^ (-(19 / 40 : ℝ)))) Y s ≤
      clusG 1 absCoef (fun X s => 256 * N X s) Y s := by
    refine clusG_abs_mono (fun X s => mul_nonneg (Nat.cast_nonneg _) (by positivity)) (fun X s => ?_) Y s
    refine le_trans ?_ (le_mul_of_one_le_left (hN0 X s) (by norm_num))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hN.le_letNorm s) (Nat.cast_nonneg _)
  have h10 : (1 : ℝ) ≤ (1 + ((16 * 𝒟.R' * s : ℕ) : ℝ)) ^ 64 * 8 ^ 8 := by
    have h11 : (1 : ℝ) ≤ (1 + ((16 * 𝒟.R' * s : ℕ) : ℝ)) ^ 64 :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg (16 * 𝒟.R' * s) : (0 : ℝ) ≤ _)])
    nlinarith
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [Nat.cast_zero, zero_mul]
    positivity
  · calc (s : ℝ) * clusG 1 absCoef (famMaj (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R')
          (20 * 𝒟.H' ^ (-(19 / 40 : ℝ)))) Y s
        ≤ (Real.exp (-𝒟.clusExp) * Real.exp (𝒟.clusExp * s)) * clusG 1 absCoef (fun X s => 256 * N X s) Y s :=
          mul_le_mul (nat_le_exp hL.one_le hs) hc (clusG_nonneg (fun X s =>
            mul_nonneg (Nat.cast_nonneg _) (by positivity)) _ _) (by positivity)
      _ ≤ (Real.exp (-𝒟.clusExp) * Real.exp (𝒟.clusExp * s)) * (((1 + ((16 * 𝒟.R' * s : ℕ) : ℝ)) ^ 64 * 8 ^ 8) *
          clusG 1 absCoef (fun X s => 256 * N X s) Y s) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hc0 h10) (by positivity)
      _ = _ := by ring

lemma lowAt_eq (m : ℕ) [NeZero m] (V : TorusConfig M m) (o : TorusSite m) (Y : Finset (TorusSite m)) :
    𝒟.lowAt m V o Y = markLow (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') (𝒟.model.law m) (𝒟.cutV m V)
      (fun i => StepModel.vacAnchor m i = o) Y := rfl

/-- One part on a small support. -/
theorem lowAt_le (hF : 𝒟.LetterFacts) (hN : 𝒟.FamNums) {m : ℕ} [NeZero m] (hm : 2 ^ 12 * (𝒟.R' + 1) ≤ m)
    {V : TorusConfig M m} (o : TorusSite m) {Y : Finset (TorusSite m)} (hV : SmallOnTorus M m (4 * 𝒟.t') Y V) :
    |𝒟.lowAt m V o Y| ≤ 𝒟.partMaj m Y := by
  rw [lowAt_eq]
  refine markLow_le (cutV_meas hF m V) hN.kap_le (fun i hi Z => ?_) hN.kap_pos.le _
  exact (hF.small m hm i _ (anchor_mem_supp i)).abs_le (q := V) (fun e h1 h2 => hV e (hi h1) (hi h2)) Z

/-! ### 2. Unions of one anchor -/

lemma lowAt_zero_of_notMem {m : ℕ} [NeZero m] (V : TorusConfig M m) {o : TorusSite m} {Y : Finset (TorusSite m)}
    (h : o ∉ Y) : 𝒟.lowAt m V o Y = 0 := by
  rw [lowAt_eq]
  exact markLow_eq_zero fun i hi ho => h (ho ▸ hi (anchor_mem_supp i))

/-- The union of a part of the anchor `o` is contained in the ball around `o`. -/
lemma lowAt_support {m : ℕ} [NeZero m] (hm : 4 ≤ m) {V : TorusConfig M m} {o : TorusSite m}
    {Y : Finset (TorusSite m)} (h : 𝒟.lowAt m V o Y ≠ 0) : ∃ X ⊆ 𝒟.ball, X.image (torMap o) = Y := by
  have ho : o ∈ Y := by by_contra h1; exact h (lowAt_zero_of_notMem V h1)
  have h2 : ∃ u, famLow (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') (𝒟.model.law m) (𝒟.cutV m V) u Y ≠ 0 := by
    by_contra h1; push Not at h1; exact h (by rw [lowAt_eq]; exact markLow_eq_zero_of h1)
  obtain ⟨u, hu⟩ := h2
  obtain ⟨s, hs, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  have h4 := record_of_clusG le_rfl (fun n r => ursOf_ne_zero_of_logCoef)
    (fun X s => TorusRecord m 𝒟.R' X s) (fun X Y s s' h1 h2 p hp hp' => h1.union h2 hp hp') (fun X s h5 => by
      obtain ⟨A, hA, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h5
      exact (famsOf_shape (L := 𝒟.L) hm (A := A) (by exact hA)).2.2.2) h3
  refine ⟨𝒟.ball.filter fun x => torMap o x ∈ Y, Finset.filter_subset _ _, ?_⟩
  ext y
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (Finset.mem_filter.mp hx).2
  · intro hy
    obtain ⟨x, hx, hd⟩ := exists_torMap_eq o y
    have h5 := h4.dist_le ho hy
    have h6 : s ≤ 4 := by have := Finset.mem_range.mp hs; omega
    refine ⟨x, Finset.mem_filter.mpr ⟨?_, hx ▸ hy⟩, hx⟩
    unfold ball ballRad
    rw [Extract.mem_ball]
    have h7 : Extract.len x = latDistNat x (0, 0) := by unfold Extract.len latDistNat; rw [sub_zero, sub_zero]
    rw [h7, hd]
    have h8 : 16 * 𝒟.R' * s ≤ 16 * 𝒟.R' * 4 := Nat.mul_le_mul_left _ h6
    omega

lemma image_inj_of_subset {S S' : Type*} [DecidableEq S] [DecidableEq S'] {φ : S → S'} {B X X' : Finset S}
    (hφ : Set.InjOn φ ↑B) (hX : X ⊆ B) (hX' : X' ⊆ B) (h : X.image φ = X'.image φ) : X = X' := by
  have h4 : ∀ {A C : Finset S}, A ⊆ B → C ⊆ B → A.image φ = C.image φ → A ⊆ C := fun {A C} hA hC hAC y hy => by
    obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp (hAC ▸ Finset.mem_image_of_mem φ hy)
    exact hφ (hC hz) (hA hy) hzy ▸ hz
  exact Finset.Subset.antisymm (h4 hX hX' h) (h4 hX' hX h.symm)

lemma zero_mem_ball : ((0, 0) : LatticeSite) ∈ 𝒟.ball := by
  unfold ball; rw [Extract.mem_ball]; simp [Extract.len]

/-- Large periods fit to the ball. -/
lemma ball_fits {m : ℕ} (hm : 2 ^ 20 * (𝒟.R' + 1) ≤ m) : 𝒟.Fits m 𝒟.ball := by
  refine ⟨fun x hx y hy => ?_, by omega⟩
  rw [Finset.insert_eq_of_mem zero_mem_ball] at hx hy
  unfold ball at hx hy
  rw [Extract.mem_ball] at hx hy
  unfold ballRad at hx hy
  have h1 : latDistNat x y ≤ Extract.len x + Extract.len y := by unfold latDistNat Extract.len; omega
  generalize latDistNat x y = d at h1 ⊢
  have h2 : 4 * d ≤ 512 * 𝒟.R' := by omega
  omega

/-- **The sum over all unions is a sum over subsets of the ball.** -/
theorem sum_lowAt {m : ℕ} [NeZero m] (hm : 2 ^ 20 * (𝒟.R' + 1) ≤ m) (V : TorusConfig M m) (o : TorusSite m)
    (φ : Finset (TorusSite m) → ℝ) :
    ∑ Y : Finset (TorusSite m), φ Y * 𝒟.lowAt m V o Y =
      ∑ X ∈ 𝒟.ball.powerset, φ (X.image (torMap o)) * 𝒟.lowAt m V o (X.image (torMap o)) := by
  have hinj : ∀ X ∈ 𝒟.ball.powerset, ∀ X' ∈ 𝒟.ball.powerset, X.image (torMap o) = X'.image (torMap o) → X = X' :=
    fun X hX X' hX' h => image_inj_of_subset ((ball_fits hm).smallX.injOn o) (Finset.mem_powerset.mp hX)
      (Finset.mem_powerset.mp hX') h
  refine Eq.trans ?_ (Finset.sum_image (f := fun Y => φ Y * 𝒟.lowAt m V o Y) (g := fun X => X.image (torMap o))
    (s := 𝒟.ball.powerset) fun X hX X' hX' h => hinj X (Finset.mem_coe.mp hX) X' (Finset.mem_coe.mp hX') h)
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun Y _ hY => ?_
  by_contra h
  obtain ⟨X, hX, hXY⟩ := lowAt_support (by omega) (right_ne_zero_of_mul h)
  exact hY (Finset.mem_image.mpr ⟨X, Finset.mem_powerset.mpr hX, hXY⟩)

/-! ### 3. The parts as functions on `ℤ²` -/

/-- Short connected sums over `ℤ²` with couplings `lam`. -/
noncomputable def latLow (𝒟 : VacData M σ) (pm : Finset (LatticeSite × LocIdx 𝒟.L) →
    (LatticeSite × LocIdx 𝒟.L → ℝ) → (LatticeSite → M.G) → ℝ) (lam : LatticeSite × LocIdx 𝒟.L → ℝ)
    (X : Finset LatticeSite) (q : LatticeSite → M.G) : ℝ :=
  ∑ s ∈ Finset.range 5, clusG 1 logCoef (fun X s => ∑ A ∈ plFams 𝒟.L 𝒟.R' s X, pm A lam q) X s

/-- The part of the anchor `0` with union `X`. -/
noncomputable def latMark (𝒟 : VacData M σ) (pm : Finset (LatticeSite × LocIdx 𝒟.L) →
    (LatticeSite × LocIdx 𝒟.L → ℝ) → (LatticeSite → M.G) → ℝ) (X : Finset LatticeSite)
    (q : LatticeSite → M.G) : ℝ :=
  ∫ r in (0 : ℝ)..1, deriv (fun e : ℝ => 𝒟.latLow pm (fun j => r + if j.1 = (0, 0) then e else 0) X q) 0

variable {pm : Finset (LatticeSite × LocIdx 𝒟.L) → (LatticeSite × LocIdx 𝒟.L → ℝ) → (LatticeSite → M.G) → ℝ}

lemma latLow_local (hpm : 𝒟.IsPlane pm) (lam : LatticeSite × LocIdx 𝒟.L → ℝ) (X : Finset LatticeSite) :
    DependsOnSites X (𝒟.latLow pm lam X) := fun q q' h =>
  Finset.sum_congr rfl fun _ _ => clusG_congr fun _ hX' _ _ => Finset.sum_congr rfl fun _A hA =>
    hpm.loc _ _ q q' fun _j hj x hx => h x (hX' (plSupp_sub hA hj (mem_plSupp.mpr hx)))

lemma latMark_local (hpm : 𝒟.IsPlane pm) (X : Finset LatticeSite) : DependsOnSites X (𝒟.latMark pm X) := by
  intro q q' h
  unfold latMark
  simp only [latLow_local hpm _ X q q' h]

/-- **On every large torus the parts of an anchor are functions of the spins seen from the anchor.** -/
theorem lowAt_image (hpm : 𝒟.IsPlane pm) {m : ℕ} [NeZero m] (hm : 2 ^ 13 * (𝒟.R' + 1) ≤ m) {X : Finset LatticeSite}
    (hX : LatSmall m (insert (0, 0) X)) (V : TorusConfig M m) (o : TorusSite m) :
    𝒟.lowAt m V o (X.image (torMap o)) = 𝒟.latMark pm X (anchoredCfg V o) := by
  have hXs : LatSmall m X := hX.mono (Finset.subset_insert _ _)
  have key : ∀ r e : ℝ, famLow (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') (𝒟.model.law m) (𝒟.cutV m V)
      (fun i => r + if StepModel.vacAnchor m i = o then e else 0) (X.image (torMap o)) =
      𝒟.latLow pm (fun j => r + if j.1 = (0, 0) then e else 0) X (anchoredCfg V o) := by
    intro r e
    unfold famLow latLow
    refine Finset.sum_congr rfl fun s _ => clusG_image (hXs.injOn o) 1 logCoef fun X' hX' s' _ => ?_
    change ∑ A ∈ famsOf (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') s' (X'.image (torMap o)), famMean _ _ _ A = _
    rw [fams_transport (hXs.mono hX') (by omega) o s']
    refine Finset.sum_congr rfl fun A hA => hpm.eq m o A (fun i hi j hj => ?_) (by omega) _ _ (fun j hj => ?_) V
    · exact supp_dist_le hXs ((plSupp_sub hA hi).trans hX') (hX' (plSupp_sub hA hj (self_mem_plSupp _ j)))
    · unfold placeAt
      rw [vacAnchor_placeIdx]
      have h1 : torMap o j.1 = o ↔ j.1 = (0, 0) := by
        constructor
        · intro h2
          refine hX.injOn o (Finset.mem_insert_of_mem (hX' (plSupp_sub hA hj (self_mem_plSupp _ j))))
            (Finset.mem_insert_self _ _) ?_
          rw [h2, torMap_zero]
        · intro h2; rw [h2, torMap_zero]
      simp only [h1]
  rw [lowAt_eq]
  unfold markLow latMark
  refine intervalIntegral.integral_congr fun r _ => congrArg (fun f : ℝ → ℝ => deriv f 0) (funext fun e => ?_)
  convert key r e

lemma latMark_fold (hpm : 𝒟.IsPlane pm) {m : ℕ} [NeZero m] {X : Finset LatticeSite} (hX : 𝒟.Fits m X)
    (q : LatticeSite → M.G) : 𝒟.latMark pm X q = 𝒟.lowAt m (foldCfg m q) 0 (X.image (torMap 0)) := by
  rw [lowAt_image hpm hX.large hX.small]
  refine latMark_local hpm X _ _ fun x hx => ?_
  change q x = q (cellLift (torMap 0 x))
  rw [hX.cell hx]

lemma latMark_zero_of_notMem (hpm : 𝒟.IsPlane pm) {X : Finset LatticeSite} (h : ((0, 0) : LatticeSite) ∉ X)
    (q : LatticeSite → M.G) : 𝒟.latMark pm X q = 0 := by
  obtain ⟨m, hm0, hm⟩ := 𝒟.exists_fits X
  rw [latMark_fold hpm hm]
  refine lowAt_zero_of_notMem _ fun h1 => h ?_
  obtain ⟨x, hx, hx0⟩ := Finset.mem_image.mp h1
  have h2 : x = (0, 0) := hm.small.injOn 0 (Finset.mem_insert_of_mem hx) (Finset.mem_insert_self _ _) (by
    rw [hx0, torMap_zero])
  exact h2 ▸ hx

/-! ### 4. Symmetries and measurability -/

lemma lowAt_spin (hF : 𝒟.LetterFacts) (m : ℕ) [NeZero m] (u v : M.G) (V : TorusConfig M m) (o : TorusSite m)
    (Y : Finset (TorusSite m)) : 𝒟.lowAt m (fun x => u * V x * v) o Y = 𝒟.lowAt m V o Y := by
  rw [lowAt_eq, lowAt_eq]
  unfold markLow
  have h1 : ∀ lam, famLow (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') (𝒟.model.law m) (𝒟.cutV m fun x => u * V x * v)
      lam Y = famLow (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') (𝒟.model.law m) (𝒟.cutV m V) lam Y := fun lam =>
    famLow_congr fun A _ => hF.spin m u v V lam A
  simp only [h1]

/-- Turns act on the families with couplings. -/
theorem famAct_turn {m : ℕ} [NeZero m] (hS : 𝒟.model.VacSym m) (g : Fin 8) (V : TorusConfig M m)
    {u u' : StepModel.VacIdx m 𝒟.L → ℝ} (hu : ∀ i, u' (StepModel.vac_idx m 𝒟.L g i) = u i) (s : ℕ)
    (X : Finset (TorusSite m)) :
    famAct (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') (𝒟.model.law m) (𝒟.cutV m V) u' s
        (X.image (vac_turn (0 : ZMod m) g)) =
      famAct (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') (𝒟.model.law m) (𝒟.cutV m fun x => V (coarseTurn m g x))
        u s X := by
  have hletter : ∀ i Z, 𝒟.cutV m (fun x => V (coarseTurn m g x)) i
      (vac_perm (StepModel.vac_coord m 𝒟.L M.dim g) Z) = 𝒟.cutV m V (StepModel.vac_idx m 𝒟.L g i) Z := by
    intro i Z
    change (∏ x ∈ StepModel.vac_reach m 𝒟.R i, _) * _ = (∏ x ∈ StepModel.vac_reach m 𝒟.R _, _) * _
    rw [𝒟.model.vac_vertex_turn m g V hS, 𝒟.model.vac_angle_turn m g V hS, StepModel.vac_reach_turn,
      Finset.prod_image fun x _ y _ h => (vac_turn _ g).injective h]
    rfl
  symm
  unfold famAct
  refine Finset.sum_equiv (Equiv.finsetCongr (StepModel.vac_idx m 𝒟.L g)) (fun A => ?_) fun A _ => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.finsetCongr_apply, Finset.map_nonempty,
      Finset.card_map]
    rw [vac_connected_map _ _ (vac_turn (0 : ZMod m) g) (StepModel.vac_supp_turn m 𝒟.L 𝒟.R' g)]
    have h1 : (A.map (StepModel.vac_idx m 𝒟.L g).toEmbedding).biUnion (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') =
        (A.biUnion (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R')).image (vac_turn (0 : ZMod m) g) := by
      rw [Finset.map_eq_image, Finset.image_biUnion, Finset.biUnion_image]
      exact Finset.biUnion_congr rfl fun i _ => StepModel.vac_supp_turn m 𝒟.L 𝒟.R' g i
    rw [h1, (Finset.image_injective (vac_turn (0 : ZMod m) g).injective).eq_iff]
  · unfold famMean StepModel.law
    rw [← vac_integral_perm _ (StepModel.vac_coord m 𝒟.L M.dim g)]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)
      simp only [Equiv.finsetCongr_apply, Finset.prod_map, hletter, Equiv.coe_toEmbedding, hu]
    · intro p p'
      simp only [Matrix.of_apply]
      exact if_congr Iff.rfl (hS.cov g p.1 p'.1) rfl

lemma lowAt_turn {m : ℕ} [NeZero m] (hS : 𝒟.model.VacSym m) (g : Fin 8) (V : TorusConfig M m)
    (Y : Finset (TorusSite m)) :
    𝒟.lowAt m V 0 (Y.image (vac_turn (0 : ZMod m) g)) = 𝒟.lowAt m (fun x => V (coarseTurn m g x)) 0 Y := by
  rw [lowAt_eq, lowAt_eq]
  unfold markLow
  have h0 : ∀ Y : TorusSite m, coarseTurn m g Y = 0 ↔ Y = 0 := fun Y => by
    have h1 : coarseTurn m g (0 : TorusSite m) = 0 := by
      have h2 := vac_proj_sym m g (0, 0)
      rw [vac_sym_zero] at h2
      have h3 : projTorus m (0, 0) = (0 : TorusSite m) := by unfold projTorus; ext <;> simp
      rw [h3] at h2; exact h2.symm
    constructor
    · intro h2; exact (vac_turn (0 : ZMod m) g).injective (h2.trans h1.symm)
    · rintro rfl; exact h1
  have key : ∀ r e : ℝ, famLow (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') (𝒟.model.law m) (𝒟.cutV m V)
      (fun i => r + if StepModel.vacAnchor m i = 0 then e else 0) (Y.image (vac_turn (0 : ZMod m) g)) =
      famLow (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') (𝒟.model.law m) (𝒟.cutV m fun x => V (coarseTurn m g x))
        (fun i => r + if StepModel.vacAnchor m i = 0 then e else 0) Y := fun r e =>
    famLow_image (vac_turn (0 : ZMod m) g).injective.injOn fun X _ s => famAct_turn hS g V (fun i => by
      rw [StepModel.vac_anchor_turn]; simp only [h0]) s X
  refine intervalIntegral.integral_congr fun r _ => congrArg (fun f : ℝ → ℝ => deriv f 0) (funext fun e => ?_)
  convert key r e

lemma latMark_square (hpm : 𝒟.IsPlane pm) (hS : ∀ (m : ℕ) [NeZero m], 𝒟.model.VacSym m) (X : Finset LatticeSite)
    (g : Fin 8) (q : LatticeSite → M.G) :
    𝒟.latMark pm (X.image (squareSym g)) q = 𝒟.latMark pm X fun x => q (squareSym g x) := by
  obtain ⟨m, hm0, hm⟩ := 𝒟.exists_fits (X ∪ X.image (squareSym g))
  have hX := hm.mono Finset.subset_union_left
  have hX' := hm.mono (Finset.subset_union_right (s₁ := X))
  have hturn : ∀ x : LatticeSite, torMap (0 : TorusSite m) (squareSym g x) = coarseTurn m g (torMap 0 x) := fun x => by
    unfold torMap coarseTurn
    rw [zero_add, zero_add, vac_proj_sym]
  have h1 : (X.image (squareSym g)).image (torMap (0 : TorusSite m)) =
      (X.image (torMap 0)).image (vac_turn (0 : ZMod m) g) := by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun x _ => hturn x
  rw [latMark_fold hpm hX', h1, lowAt_turn (hS m), lowAt_image hpm hX.large hX.small]
  refine latMark_local hpm X _ _ fun x hx => ?_
  change q (cellLift (coarseTurn m g (torMap 0 x))) = q (squareSym g x)
  rw [← hturn, hX'.cell (Finset.mem_image_of_mem _ hx)]

lemma latMark_spin (hF : 𝒟.LetterFacts) (hpm : 𝒟.IsPlane pm) (X : Finset LatticeSite) (u v : M.G)
    (q : LatticeSite → M.G) : 𝒟.latMark pm X (fun x => u * q x * v) = 𝒟.latMark pm X q := by
  obtain ⟨m, hm0, hm⟩ := 𝒟.exists_fits X
  rw [latMark_fold hpm hm, latMark_fold hpm hm]
  exact lowAt_spin hF m u v (foldCfg m q) 0 _

lemma latMark_meas (hF : 𝒟.LetterFacts) (hpm : 𝒟.IsPlane pm) (X : Finset LatticeSite) :
    Measurable (𝒟.latMark pm X) := by
  obtain ⟨m, hm0, hm⟩ := 𝒟.exists_fits X
  rw [show 𝒟.latMark pm X = fun q => 𝒟.lowAt m (foldCfg m q) 0 (X.image (torMap 0)) from
    funext fun q => latMark_fold hpm hm q]
  have h1 : Measurable fun V : TorusConfig M m => 𝒟.lowAt m V 0 (X.image (torMap 0)) :=
    markLow_meas (W := fun V => 𝒟.cutV m V) (fun i => hF.meas m i) (fun V i => hF.bdd m V i) _ _
  exact h1.comp (measurable_foldCfg m)

/-! ### 5. The function `lowAnchor` -/

lemma lowAnchor_eq (hpm : 𝒟.IsPlane pm) (q : LatticeSite → M.G) :
    𝒟.lowAnchor q = ∑ X ∈ 𝒟.ball.powerset, 𝒟.latMark pm X q := by
  have hf := ball_fits (𝒟 := 𝒟) (m := 𝒟.refPer) le_rfl
  have h1 := sum_lowAt (𝒟 := 𝒟) (m := 𝒟.refPer) le_rfl (foldCfg 𝒟.refPer q) 0 fun _ => 1
  simp only [one_mul] at h1
  unfold lowAnchor
  rw [h1]
  exact Finset.sum_congr rfl fun X hX => (latMark_fold hpm (hf.mono (Finset.mem_powerset.mp hX)) q).symm

/-- Reindexing of the subsets of the ball. -/
lemma sum_ball_turn (g : Fin 8) (f : Finset LatticeSite → ℝ) :
    ∑ X ∈ 𝒟.ball.powerset, f (X.image (squareSym g)) = ∑ X ∈ 𝒟.ball.powerset, f X := by
  have hinj : Function.Injective fun X : Finset LatticeSite => X.image (squareSym g) :=
    Finset.image_injective (squareSym_injective g)
  have h1 : 𝒟.ball.powerset.image (fun X => X.image (squareSym g)) = 𝒟.ball.powerset := by
    refine Finset.eq_of_subset_of_card_le (fun Y hY => ?_) (by rw [Finset.card_image_of_injective _ hinj])
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hY
    refine Finset.mem_powerset.mpr ((Finset.image_subset_image (Finset.mem_powerset.mp hX)).trans ?_)
    exact (vac_ball_square _ g).le
  conv_rhs => rw [← h1]
  rw [Finset.sum_image fun X _ X' _ h => hinj h]

/-- **The parts with good unions are small together.** -/
theorem latMark_sum_le (G_kp : KoteckyPreissFacts) (hF : 𝒟.LetterFacts) (hL : 𝒟.LowNums) (hpm : 𝒟.IsPlane pm)
    (q : LatticeSite → M.G) :
    ∑ X ∈ 𝒟.ball.powerset, (if GoodOn M 𝒟.t' X q then |𝒟.latMark pm X q| else 0) ≤ 𝒟.H' ^ (-(2 / 5 : ℝ)) := by
  have hN := hL.fam
  have hf := ball_fits (𝒟 := 𝒟) (m := 𝒟.refPer) le_rfl
  have hm4 : 4 ≤ 𝒟.refPer := by unfold refPer; omega
  have hm12 : 2 ^ 12 * (𝒟.R' + 1) ≤ 𝒟.refPer := by unfold refPer; omega
  have hinj : ∀ X ∈ 𝒟.ball.powerset, ∀ X' ∈ 𝒟.ball.powerset,
      X.image (torMap (0 : TorusSite 𝒟.refPer)) = X'.image (torMap 0) → X = X' :=
    fun X hX X' hX' h => image_inj_of_subset (hf.smallX.injOn 0) (Finset.mem_powerset.mp hX)
      (Finset.mem_powerset.mp hX') h
  refine le_trans ?_ (partMaj_hit G_kp hL hm4 (0 : TorusSite 𝒟.refPer)
    (𝒟.ball.powerset.image fun X => X.image (torMap 0)))
  rw [Finset.sum_filter, Finset.sum_image hinj]
  refine Finset.sum_le_sum fun X hX => ?_
  have hX' := hf.mono (Finset.mem_powerset.mp hX)
  split_ifs with h1 h2 h2
  · rw [latMark_fold hpm hX']
    refine lowAt_le hF hN hm12 0 (smallOnTorus_of_goodOnTorus hN.t'_pos ?_)
    rw [goodOn_iff_torus hm4 _ _ _ hX'.smallX]
    refine (goodOn_local _ _ fun x hx => ?_).mpr h1
    change q (cellLift (torMap 0 x)) = q x
    rw [hX'.cell hx]
  · rw [latMark_zero_of_notMem hpm fun h3 => h2 ?_, abs_zero]
    have h4 := Finset.mem_image_of_mem (torMap (0 : TorusSite 𝒟.refPer)) h3
    rwa [torMap_zero] at h4
  · exact partMaj_nonneg hN _ _
  · exact le_rfl

lemma goodOn_one {t : ℝ} (ht : 0 < t) (X : Finset LatticeSite) : GoodOn M t X fun _ => (1 : M.G) := by
  intro e _ _
  unfold latBondChord
  rw [chordDist_self']; exact ht.le

/-- The part of `lowAnchor` with good unions, minus `lowAnchor` when the ball is good. -/
noncomputable def lowBad (𝒟 : VacData M σ) (pm : Finset (LatticeSite × LocIdx 𝒟.L) →
    (LatticeSite × LocIdx 𝒟.L → ℝ) → (LatticeSite → M.G) → ℝ) (q : LatticeSite → M.G) : ℝ :=
  if GoodOn M 𝒟.t' 𝒟.ball q then 0 else
    ∑ X ∈ 𝒟.ball.powerset, if GoodOn M 𝒟.t' X q then 𝒟.latMark pm X q else 0

lemma lowBad_add (hpm : 𝒟.IsPlane pm) (q : LatticeSite → M.G) :
    ∑ X ∈ 𝒟.ball.powerset, (if GoodOn M 𝒟.t' X q then 𝒟.latMark pm X q else 0) =
      (if GoodOn M 𝒟.t' 𝒟.ball q then 𝒟.lowAnchor q else 0) + 𝒟.lowBad pm q := by
  unfold lowBad
  split_ifs with h
  · rw [add_zero, lowAnchor_eq hpm]
    exact Finset.sum_congr rfl fun X hX => ite_eq_left fun e h1 h2 =>
      h e (Finset.mem_powerset.mp hX h1) (Finset.mem_powerset.mp hX h2)
  · rw [zero_add]

lemma lowBad_sq (hpm : 𝒟.IsPlane pm) (hS : ∀ (m : ℕ) [NeZero m], 𝒟.model.VacSym m) (g : Fin 8)
    (q : LatticeSite → M.G) : 𝒟.lowBad pm (fun x => q (squareSym g x)) = 𝒟.lowBad pm q := by
  have h1 : GoodOn M 𝒟.t' 𝒟.ball (fun x => q (squareSym g x)) ↔ GoodOn M 𝒟.t' 𝒟.ball q := by
    rw [← goodOn_square]
    unfold ball
    rw [vac_ball_square]
  unfold lowBad
  simp only [h1]
  congr 1
  rw [← sum_ball_turn g fun X => if GoodOn M 𝒟.t' X q then 𝒟.latMark pm X q else 0]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [latMark_square hpm hS]
  simp only [goodOn_square]

end VacData

/-! ### 6. The regime -/

/-- The numerical facts for the parts of one anchor hold in the regime. -/
theorem low_nums {M : PCMGroupRep} {hM : IsSimpleNonAbelianModel M}
    {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {K : O4Consts} {d0 σ : ℝ} :
    VacRegime M hM T K d0 σ fun 𝒟 _ => 𝒟.LowNums := by
  have h1 : VacRegime M hM T K d0 σ fun 𝒟 (_ : ℝ) =>
      Real.exp (-𝒟.clusExp) * (8 ^ 8 * (17 * (𝒟.R' : ℝ)) ^ 64 * 𝒟.H' ^ (-(1 / 100 : ℝ))) ≤ 𝒟.H' ^ (-(2 / 5 : ℝ)) := by
    refine VacRegime.of_scales 0 fun L hL Cadm P hC ε hε => ?_
    have e1 := eventually_polylog_mul_le (Real.exp 71 * (8 ^ 8 * 17 ^ 64)) 64 0
      (show (-(45 / 100 : ℝ)) < -(2 / 5 : ℝ) by norm_num)
    filter_upwards [eventually_ge_atTop 1, e1] with H' h2 e1
    rintro 𝒟 hDL hDC hDP hDH - -
    have hH0 : 0 < H' := by linarith
    simp only [Real.rpow_zero, one_pow, mul_one] at e1
    have hRdef : 𝒟.R' = levelRad H' := by unfold VacData.R'; rw [hDH]
    have h3 : Real.exp (-𝒟.clusExp) * H' ^ (-(1 / 100 : ℝ)) = Real.exp 71 * H' ^ (-(45 / 100 : ℝ)) := by
      unfold VacData.clusExp
      rw [hDH, ← VacData.exp_log_mul hH0, ← VacData.exp_log_mul hH0, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [hRdef, hDH]
    calc Real.exp (-𝒟.clusExp) * (8 ^ 8 * (17 * (levelRad H' : ℝ)) ^ 64 * H' ^ (-(1 / 100 : ℝ)))
        = 8 ^ 8 * (17 * (levelRad H' : ℝ)) ^ 64 * (Real.exp (-𝒟.clusExp) * H' ^ (-(1 / 100 : ℝ))) := by ring
      _ = Real.exp 71 * (8 ^ 8 * 17 ^ 64) * (levelRad H' : ℝ) ^ 64 * H' ^ (-(45 / 100 : ℝ)) := by rw [h3]; ring
      _ ≤ _ := e1
  refine (fam_nums.and (VacData.scales.and h1)).mono ?_
  rintro 𝒟 ε - ⟨h2, h3, h4⟩
  refine ⟨h2, h3.small_one, ?_, h4⟩
  have h5 : (0 : ℝ) ≤ gasExponent := by unfold gasExponent; positivity
  linarith [h3.exp_le]

/-- The function `lowAnchor` depends on the spins of the ball only. It is measurable and has the
symmetries of a bulk error. Its value at constant spins is small. -/
theorem lowAnchor_exact (G_kp : KoteckyPreissFacts) (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (K : O4Consts)
    (d0 : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    VacRegime M hM T K d0 σ fun 𝒟 _ =>
      DependsOnSites 𝒟.ball 𝒟.lowAnchor ∧ Measurable 𝒟.lowAnchor ∧
      (∀ (u v : M.G) q, 𝒟.lowAnchor (fun x => u * q x * v) = 𝒟.lowAnchor q) ∧
      (∀ (g : Fin 8) q, 𝒟.lowAnchor (fun x => q (squareSym g x)) = 𝒟.lowAnchor q) ∧
      |𝒟.lowAnchor fun _ => 1| ≤ 𝒟.H' ^ (-(2 / 5 : ℝ)) := by
  refine ((letter_facts M hM T hT K d0 hσ).and (low_nums.and (model_sym M hM T K d0))).mono ?_
  rintro 𝒟 ε - ⟨hF, hL, hS⟩
  obtain ⟨pm, hpm⟩ := hF.plane
  have heq : 𝒟.lowAnchor = fun q => ∑ X ∈ 𝒟.ball.powerset, 𝒟.latMark pm X q := funext (VacData.lowAnchor_eq hpm)
  refine ⟨fun q q' h => ?_, ?_, fun u v q => ?_, fun g q => ?_, ?_⟩
  · simp only [heq]
    exact Finset.sum_congr rfl fun X hX => VacData.latMark_local hpm X q q' fun x hx =>
      h x (Finset.mem_powerset.mp hX hx)
  · rw [heq]
    exact Finset.measurable_fun_sum _ fun X _ => VacData.latMark_meas hF hpm X
  · simp only [heq]
    exact Finset.sum_congr rfl fun X _ => VacData.latMark_spin hF hpm X u v q
  · simp only [heq]
    rw [← VacData.sum_ball_turn g fun X => 𝒟.latMark pm X q]
    exact Finset.sum_congr rfl fun X _ => (VacData.latMark_square hpm hS X g q).symm
  · refine le_trans ?_ (VacData.latMark_sum_le G_kp hF hL hpm fun _ => 1)
    simp only [heq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun X _ => ?_))
    rw [ite_eq_left (VacData.goodOn_one hL.fam.t'_pos X)]

/-- The sum of the short connected sums over all good supports is the sum of `lowAnchor` over the anchors with a good
ball, up to a correction. -/
theorem low_split (G_kp : KoteckyPreissFacts) (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (K : O4Consts)
    (d0 : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    VacRegime M hM T K d0 σ fun 𝒟 _ => ∃ C : ErrFamily M,
      C.IsCorrection 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H' gasExponent (1 / 8 * 𝒟.H' ^ (-(1 / 4 : ℝ))) ∧
      ∀ (m : ℕ) [NeZero m], 𝒟.Per m → ∀ V : TorusConfig M m,
        (∑ Y : Finset (TorusSite m), if GoodOnTorus M m 𝒟.t' Y V then 𝒟.lowSum m V Y else 0) =
          (∑ o : TorusSite m, if GoodOn M 𝒟.t' 𝒟.ball (anchoredCfg V o) then
            𝒟.lowAnchor (anchoredCfg V o) else 0) + C.bareSum 𝒟.R' m V := by
  refine ((letter_facts M hM T hT K d0 hσ).and (low_nums.and ((model_sym M hM T K d0).and
    ((period_short M hM T K d0).and VacData.scales)))).mono ?_
  rintro 𝒟 ε - ⟨hF, hL, hS, hper, hs⟩
  obtain ⟨pm, hpm⟩ := hF.plane
  have hH0 : 0 < 𝒟.H' := by linarith [hs.one_le_H']
  have hloc : DependsOnSites 𝒟.ball (𝒟.lowBad pm) := fun q q' h => by
    unfold VacData.lowBad
    simp only [goodOn_local 𝒟.t' 𝒟.ball h]
    congr 1
    refine Finset.sum_congr rfl fun X hX => ?_
    have h1 : ∀ x ∈ X, q x = q' x := fun x hx => h x (Finset.mem_powerset.mp hX hx)
    simp only [goodOn_local 𝒟.t' X h1, VacData.latMark_local hpm X q q' h1]
  have hmeas : Measurable (𝒟.lowBad pm) :=
    Measurable.ite (measurableSet_goodOn _ _) measurable_const (Finset.measurable_fun_sum _ fun X _ =>
      Measurable.ite (measurableSet_goodOn _ _) (VacData.latMark_meas hF hpm X) measurable_const)
  have hspin : ∀ (u v : M.G) q, 𝒟.lowBad pm (fun x => u * q x * v) = 𝒟.lowBad pm q := fun u v q => by
    unfold VacData.lowBad
    simp only [goodOn_mul, VacData.latMark_spin hF hpm]
  have hshape : (ErrFamily.single 𝒟.ball VacData.ballLoad (𝒟.lowBad pm)).Str 𝒟.R' 𝒟.Per :=
    single_str _ _ (vac_ball_shape hs.one_le_R') hloc hmeas hspin (fun g q => VacData.lowBad_sq hpm hS g q)
      fun g => vac_ball_square _ g
  refine ⟨ErrFamily.single 𝒟.ball VacData.ballLoad (𝒟.lowBad pm),
    (single_isCorrection (K := 𝒟.H' ^ (-(2 / 5 : ℝ))) (Real.rpow_nonneg hH0.le _) hshape (fun q => ?_)
      fun q hq => ite_eq_left hq).mono hs.const_le, fun m _ hm V => ?_⟩
  · unfold VacData.lowBad
    split_ifs
    · rw [abs_zero]; exact Real.rpow_nonneg hH0.le _
    · refine le_trans ((Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun X _ => ?_)))
        (VacData.latMark_sum_le G_kp hF hL hpm q)
      split_ifs
      · rfl
      · exact abs_zero
  · obtain ⟨hm4, hmR⟩ := hper m hm
    have hm20 : 2 ^ 20 * (𝒟.R' + 1) ≤ m := le_trans (Nat.mul_le_mul_right _ (by norm_num)) hmR
    have hfit := VacData.ball_fits (𝒟 := 𝒟) hm20
    rw [single_bareSum (short_of_period hmR), ← Finset.sum_add_distrib]
    have h1 : ∀ Y : Finset (TorusSite m), (if GoodOnTorus M m 𝒟.t' Y V then 𝒟.lowSum m V Y else 0) =
        ∑ o : TorusSite m, (if GoodOnTorus M m 𝒟.t' Y V then 1 else 0) * 𝒟.lowAt m V o Y := fun Y => by
      rw [← Finset.mul_sum]
      have h2 : ∑ o : TorusSite m, 𝒟.lowAt m V o Y = 𝒟.lowSum m V Y :=
        sum_markLow (supp := StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') (μ := 𝒟.model.law m) (w := 𝒟.cutV m V)
          (StepModel.vacAnchor m) (VacData.cutV_meas hF m V) (fun i => hF.bdd m V i) Y
      rw [h2]
      split_ifs <;> simp
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [VacData.sum_lowAt hm20 V o fun Y => if GoodOnTorus M m 𝒟.t' Y V then 1 else 0,
      ← VacData.lowBad_add hpm]
    refine Finset.sum_congr rfl fun X hX => ?_
    have hX' := hfit.mono (Finset.mem_powerset.mp hX)
    rw [VacData.lowAt_image hpm hX'.large hX'.small]
    simp only [goodOn_iff_torus hm4 𝒟.t' V o hX'.smallX]
    split_ifs <;> simp

end PCMMassGap
