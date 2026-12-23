-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumLoc30B
public import PCMMassGap.Proofs.SectionThreeVacuumMeas30B
public import PCMMassGap.Proofs.SectionThreeVacuumTransport30B
public import PCMMassGap.Proofs.SectionThreeGasExactChartTr30B
public import PCMMassGap.Proofs.SectionThreeGasExactLaw30B
public import PCMMassGap.Proofs.SectionThreeGasExactPos30B
import Mathlib

/-!
# Section 3, the vacuum part: means of families of vertices as functions on `ℤ²`

Translations and changes of the period carry the vertices of a family along, and the window covariance on the sites
that they read. So the mean of a family on any large torus is its mean on one reference torus.

* `at_placeIdx`: a similarity without a turn carries placed vertices to placed vertices.
* `famMean_tr`: means of families on two tori agree.
* `letter_plane`: the means are functions on `ℤ²`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical Filter

variable {M : PCMGroupRep}

/-! ### 1. Placed vertices under a similarity -/

section Place

variable {σ : ℝ} {𝒟 : GasData M σ} {m m' : ℕ} [NeZero m] [NeZero m']

/-- **A similarity without a turn carries placed vertices to placed vertices.** -/
lemma at_placeIdx (S : exa_Sim 𝒟 m m') (hs : S.s = 0) {Y : TorusSite m} (hY : S.In 0 Y) (l : LocIdx 𝒟.L) :
    S.at (.vac (placeIdx m 𝒟.L Y l)) = .vac (placeIdx m' 𝒟.L (S.C Y) l) := by
  have hrC : ∀ g : Fin 8, S.rC g (coarseTurn m (vac_inv g) Y) = coarseTurn m' (vac_inv g) (S.C Y) := by
    intro g
    refine (vac_turn (0 : ZMod m') g).injective ?_
    have h1 := S.exa_turn_rC g (coarseTurn m (vac_inv g) Y)
    rw [hs, vac_zero_mul, coarseTurn_inv] at h1
    exact h1.trans (coarseTurn_inv g (S.C Y)).symm
  have hF : ∀ p, S.F (vac_pt m 𝒟.L Y p) = vac_pt m' 𝒟.L (S.C Y) p := fun p => by
    rw [S.pt hY p, hs]; rfl
  have hrF : ∀ (g : Fin 8) p, S.rF g (vac_pt m 𝒟.L (coarseTurn m (vac_inv g) Y) p) =
      vac_pt m' 𝒟.L (coarseTurn m' (vac_inv g) (S.C Y)) p := by
    intro g p
    refine (vac_turn ((𝒟.L - 1 : ℕ) : ZMod (m' * 𝒟.L)) g).injective ?_
    have h1 := S.exa_turn_rF g (vac_pt m 𝒟.L (coarseTurn m (vac_inv g) Y) p)
    rw [hs, vac_zero_mul, vac_fineTurn_pt, coarseTurn_inv, hF] at h1
    refine h1.trans ?_
    have h2 := vac_fineTurn_pt g (coarseTurn m' (vac_inv g) (S.C Y)) p
    rw [coarseTurn_inv] at h2
    exact h2.symm
  have hmul : ∀ g : Fin 8, vac_mul S.s g = g := fun g => by rw [hs, vac_zero_mul]
  change Atom.vac (S.idx (placeIdx m 𝒟.L Y l)) = _
  congr 1
  rcases l with ((⟨g, c, p⟩ | g) | ⟨g, c⟩ | (⟨g, c, p⟩ | g) | p | p)
  · exact congrArg (fun f => Sum.inl (Sum.inl f)) (Prod.ext (hmul g) (Prod.ext rfl (hrF g p)))
  · exact congrArg (fun f => Sum.inl (Sum.inr f)) (Prod.ext (hmul g) (hrC g))
  · exact congrArg (fun f => Sum.inr (Sum.inl f)) (Prod.ext (hmul g) (Prod.ext rfl (hrC g)))
  · exact congrArg (fun f => Sum.inr (Sum.inr (Sum.inl (Sum.inl f)))) (Prod.ext (hmul g) (Prod.ext rfl (hrF g p)))
  · exact congrArg (fun f => Sum.inr (Sum.inr (Sum.inl (Sum.inr f)))) (Prod.ext (hmul g) (hrC g))
  · exact congrArg (fun f => Sum.inr (Sum.inr (Sum.inr (Sum.inl f)))) (hF p)
  · exact congrArg (fun f => Sum.inr (Sum.inr (Sum.inr (Sum.inr f)))) (hF p)

end Place

/-! ### 2. Regions -/

/-- Sites within `r` of the anchors of a family. -/
def famBall {L : ℕ} (A : Finset (LatticeSite × LocIdx L)) (r : ℕ) : Finset LatticeSite := A.biUnion (plSupp L r)

lemma mem_famBall {L : ℕ} {A : Finset (LatticeSite × LocIdx L)} {r : ℕ} {x : LatticeSite} :
    x ∈ famBall A r ↔ ∃ j ∈ A, latDistNat j.1 x ≤ r := by
  unfold famBall
  simp only [Finset.mem_biUnion, mem_plSupp]

lemma famBall_dist {L : ℕ} {A : Finset (LatticeSite × LocIdx L)} {r n : ℕ}
    (h : ∀ i ∈ A, ∀ j ∈ A, 4 * latDistNat i.1 j.1 + 8 * r + 8 ≤ n) : exa_Small n (famBall A r) := by
  intro a ha b hb
  obtain ⟨i, hi, hia⟩ := mem_famBall.mp ha
  obtain ⟨j, hj, hjb⟩ := mem_famBall.mp hb
  have h1 := h i hi j hj
  have h2 := latDistNat_triangle a i.1 b
  have h3 := latDistNat_triangle i.1 j.1 b
  rw [latDistNat_symm a i.1] at h2
  omega

/-- The coarse chart without a turn is the placement seen from the image of the translation. -/
lemma vacp_cc_zero {n : ℕ} (o a : LatticeSite) : exa_cc n 0 o a = torMap (projTorus n o) a := by
  unfold exa_cc torMap
  have h1 : ∀ x : TorusSite n, coarseTurn n 0 x = x := fun x => rfl
  rw [h1]
  refine Prod.ext ?_ ?_ <;> simp [projTorus, latAdd, add_comm]

/-! ### 3. Means on two tori -/

namespace VacData

variable {σ : ℝ} {𝒟 : VacData M σ}

/-- Facts on the data that the comparison uses. -/
structure PlaneNums (𝒟 : VacData M σ) (ch : LieChart M 𝒟.T) : Prop where
  sc : exa_Scales (𝒟.gas ch)
  inv : 𝒟.lists.IsInvariant 𝒟.T
  wt : ∀ (g : Fin 8) (p : Fin 𝒟.L × Fin 𝒟.L), 𝒟.spec.b_wt (vac_blk g p) = 𝒟.spec.b_wt p
  R_le : 𝒟.R ≤ 2 * 𝒟.R'
  R'_le : 𝒟.R' ≤ 𝒟.R
  psd : ∀ (m : ℕ) [NeZero m], ((𝒟.gas ch).winCov m ∅).PosSemidef
  meas : ∀ (m : ℕ) [NeZero m] (i : StepModel.VacIdx m 𝒟.L), Measurable
    fun p : TorusConfig M m × EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim) => 𝒟.cutV m p.1 i p.2

/-- **Means of families on two tori.** The configurations and the couplings agree near the family. -/
theorem famMean_tr {ch : LieChart M 𝒟.T} (hD : 𝒟.PlaneNums ch) {m m' : ℕ} [NeZero m] [NeZero m'] (o o' : LatticeSite)
    (A : Finset (LatticeSite × LocIdx 𝒟.L)) (hA : ∀ i ∈ A, ∀ j ∈ A, 4 * (latDistNat i.1 j.1 + 𝒟.R') ≤ m)
    (hA' : ∀ i ∈ A, ∀ j ∈ A, 4 * (latDistNat i.1 j.1 + 𝒟.R') ≤ m') (hm : 2 ^ 12 * (𝒟.R' + 1) ≤ m)
    (hm' : 2 ^ 12 * (𝒟.R' + 1) ≤ m') {lam : StepModel.VacIdx m 𝒟.L → ℝ} {lam' : StepModel.VacIdx m' 𝒟.L → ℝ}
    (hlam : ∀ j ∈ A, lam (𝒟.placeAt m (projTorus m o) j) = lam' (𝒟.placeAt m' (projTorus m' o') j))
    {V : TorusConfig M m} {V' : TorusConfig M m'}
    (hV : ∀ j ∈ A, ∀ x, latDistNat j.1 x ≤ 𝒟.R' → V (torMap (projTorus m o) x) = V' (torMap (projTorus m' o') x)) :
    famMean (𝒟.model.law m) (𝒟.cutV m V) lam (A.image (𝒟.placeAt m (projTorus m o))) =
      famMean (𝒟.model.law m') (𝒟.cutV m' V') lam' (A.image (𝒟.placeAt m' (projTorus m' o'))) := by
  obtain ⟨hsc, hinv, hwt, hR, hR', hpsd, hmeas⟩ := hD
  set 𝒢 := 𝒟.gas ch with h𝒢
  have he3 : 3 ≤ exa_e 𝒢 := hsc.e_pos
  have he60 : 60 * exa_e 𝒢 ≤ 𝒟.R' := hsc.budget
  set e := exa_e 𝒢 with he
  set W := famBall A (13 * e) with hWdef
  have hW : exa_Small m W := famBall_dist fun i hi j hj => by have := hA i hi j hj; omega
  have hW' : exa_Small m' W := famBall_dist fun i hi j hj => by have := hA' i hi j hj; omega
  have hWR : ∀ a ∈ W, ∃ j ∈ A, latDistNat j.1 a ≤ 𝒟.R' := fun a ha => by
    obtain ⟨j, hj, h⟩ := mem_famBall.mp ha
    exact ⟨j, hj, by omega⟩
  have hper : 64 * 𝒢.R ≤ m := by change 64 * 𝒟.R ≤ m; omega
  have hper' : 64 * 𝒢.R ≤ m' := by change 64 * 𝒟.R ≤ m'; omega
  have heR : exa_e 𝒢 ≤ 𝒢.R := by change e ≤ 𝒟.R; omega
  let B : Finset (TorusSite m) := A.image fun j => torMap (projTorus m o) j.1
  have hreg : ∀ Rad, Rad ≤ 13 * e → ∀ Y, exa_reg B Rad Y → ∃ a ∈ W, exa_cc m 0 o a = Y := by
    rintro Rad hRad Y ⟨b, hb, h⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨y, hy, hd⟩ := exists_torMap_eq (torMap (projTorus m o) j.1) Y
    refine ⟨latTr j.1 y, mem_famBall.mpr ⟨j, hj, ?_⟩, ?_⟩
    · have h1 : latDistNat j.1 (latTr j.1 y) = latDistNat y (0, 0) := by unfold latDistNat latTr; simp
      rw [h1, hd]; omega
    · rw [vacp_cc_zero, ← torMap_tr]; exact hy
  let S₁ := exa_chartSim (𝒟 := 𝒢) (m := m) (m' := m') (W := W) (s₁ := 0) (s₂ := 0) (o₁ := o) (o₂ := o')
    hW hW' hsc hper hper' heR B (9 * e) (hreg _ (by omega))
  let S₂ := exa_chartSim (𝒟 := 𝒢) (m := m) (m' := m') (W := W) (s₁ := 0) (s₂ := 0) (o₁ := o) (o₂ := o')
    hW hW' hsc hper hper' heR B (13 * e) (hreg _ le_rfl)
  have hs : S₁.s = 0 := by change exa_chS 0 0 = 0; decide
  have hC : ∀ a ∈ W, S₁.C (torMap (projTorus m o) a) = torMap (projTorus m' o') a := by
    intro a ha
    have h1 := exa_chC_cc (m' := m') (s₁ := 0) (s₂ := 0) (o₁ := o) (o₂ := o') hW ha
    rw [vacp_cc_zero, vacp_cc_zero] at h1
    exact h1
  have hself : ∀ j ∈ A, j.1 ∈ W := fun j hj => mem_famBall.mpr ⟨j, hj, by simp [latDistNat]⟩
  have hin : ∀ j ∈ A, ∀ k ≤ 9, S₁.In k (torMap (projTorus m o) j.1) := fun j hj k hk =>
    ⟨_, Finset.mem_image_of_mem _ hj, by
      rw [torusSiteDist_self]
      change 0 + k * e ≤ 9 * e
      have := Nat.mul_le_mul_right e hk; omega⟩
  -- the letters
  have hagV : S₁.AgC 0 V V' := by
    rintro Y ⟨b, hb, h⟩
    obtain ⟨a, ha, haY⟩ := hreg (9 * e) (by omega) Y ⟨b, hb, by omega⟩
    rw [vacp_cc_zero] at haY
    obtain ⟨j, hj, hja⟩ := hWR a ha
    rw [← haY, hC a ha]
    exact (hV j hj a hja).symm
  have hletter : ∀ j ∈ A, ∀ (Z : EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim))
      (Z' : EuclideanSpace ℝ (TorusSite (m' * 𝒟.L) × Fin M.dim)),
      (∀ x, S₁.In 0 (blockOfFine m 𝒟.L x) → ∀ a, Z' (S₁.F x, a) = Z (x, a)) →
      𝒟.cutV m' V' (𝒟.placeAt m' (projTorus m' o') j) Z' = 𝒟.cutV m V (𝒟.placeAt m (projTorus m o) j) Z := by
    intro j hj Z Z' hZ
    let p₀ : Fin 𝒟.L × Fin 𝒟.L := (⟨0, NeZero.pos _⟩, ⟨0, NeZero.pos _⟩)
    have hag : S₁.Ag ∅ ∅ V V' (fun _ => 1) (fun _ => 1) Z Z' :=
      ⟨hwt, fun s z _ _ => by simp, hagV, fun _ _ => rfl, hZ⟩
    have hagT : S₁.AgT (fun _ => p₀) (fun _ => p₀) := fun Y _ => by rw [hs]; rfl
    have h1 := exa_Sim.exa_atomVal hag hagT (gas_inv hinv) (exa_Sim.exa_tauAg (τ := 𝒟.t') le_rfl hagV)
      (.vac (𝒟.placeAt m (projTorus m o) j)) trivial fun Y hY => by
        have h2 : Y = StepModel.vacAnchor m (𝒟.placeAt m (projTorus m o) j) := Finset.mem_singleton.mp hY
        rw [h2]
        unfold placeAt
        rw [vacAnchor_placeIdx]
        exact hin j hj 9 le_rfl
    have h2 : S₁.at (.vac (𝒟.placeAt m (projTorus m o) j)) = .vac (𝒟.placeAt m' (projTorus m' o') j) := by
      have h3 := at_placeIdx S₁ hs (hin j hj 0 (by omega)) j.2
      rw [hC _ (hself j hj)] at h3
      exact h3
    rw [h2] at h1
    exact cutV_eq_of_letter ((gas_letter (ch := ch) m' 𝒟.t' V' _ _ Z' _).symm.trans
      (h1.trans (gas_letter m 𝒟.t' V _ _ Z _)))
  -- products over the families
  have hinj : Set.InjOn (𝒟.placeAt m (projTorus m o)) ↑A :=
    plPlace_injOn (X := W) (fun a ha b hb => (Nat.le_add_right _ 8).trans (hW a ha b hb)) _ hself
  have hinj' : Set.InjOn (𝒟.placeAt m' (projTorus m' o')) ↑A :=
    plPlace_injOn (X := W) (fun a ha b hb => (Nat.le_add_right _ 8).trans (hW' a ha b hb)) _ hself
  set G : EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim) → ℝ := fun Z =>
    ∏ i ∈ A.image (𝒟.placeAt m (projTorus m o)), (Real.exp (-(lam i * 𝒟.cutV m V i Z)) - 1) with hG
  set G' : EuclideanSpace ℝ (TorusSite (m' * 𝒟.L) × Fin M.dim) → ℝ := fun Z =>
    ∏ i ∈ A.image (𝒟.placeAt m' (projTorus m' o')), (Real.exp (-(lam' i * 𝒟.cutV m' V' i Z)) - 1) with hG'
  have hGm : Measurable G := Finset.measurable_prod _ fun i _ =>
    ((((hmeas m i).comp measurable_prodMk_left).const_mul _).neg.exp).sub_const _
  have hGG : ∀ Z Z', (∀ x, S₁.In 0 (blockOfFine m 𝒟.L x) → ∀ a, Z' (S₁.F x, a) = Z (x, a)) → G' Z' = G Z := by
    intro Z Z' hZ
    simp only [hG, hG']
    rw [Finset.prod_image fun a ha b hb h => hinj' ha hb h, Finset.prod_image fun a ha b hb h => hinj ha hb h]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [hletter j hj Z Z' hZ, hlam j hj]
  -- the laws
  have hlaw : ∀ (n : ℕ) [NeZero n], 𝒟.model.law n = 𝒢.law n ∅ := by
    intro n _
    unfold StepModel.law GasData.law
    congr 1
    refine Matrix.ext fun p p' => ?_
    change (if p.2 = p'.2 then 𝒟.model.cov n p.1 p'.1 else 0) = if p.2 = p'.2 then 𝒢.winCov n ∅ p.1 p'.1 else 0
    split_ifs
    · exact GasData.model_cov 𝒢 n p.1 p'.1
    · rfl
  have hprod : ∀ (n : ℕ) [NeZero n] (F : EuclideanSpace ℝ (TorusSite (n * 𝒟.L) × Fin M.dim) → ℝ),
      ∫ Z, F Z ∂(𝒟.model.law n) = ∫ ω, F ω.2 ∂(exa_nu 𝒢 n ∅) := by
    intro n _ F
    rw [hlaw n]
    refine Eq.trans ?_ (integral_fun_snd (μ := M.productHaar (TorusSite (n * 𝒢.L))) (ν := 𝒢.law n ∅) F).symm
    rw [probReal_univ, one_smul]
    rfl
  unfold famMean
  change ∫ Z, G Z ∂(𝒟.model.law m) = ∫ Z, G' Z ∂(𝒟.model.law m')
  rw [hprod m G, hprod m' G']
  symm
  have hD4 : ∀ x : TorusSite (m * 𝒟.L), S₁.In 0 (blockOfFine m 𝒟.L x) → S₂.D 4 x := by
    rintro x ⟨b, hb, h⟩
    refine ⟨b, hb, ?_⟩
    change torusSiteDist m b (blockOfFine m 𝒟.L x) + 0 * e ≤ 9 * e at h
    change torusSiteDist m b (blockOfFine m 𝒟.L x) + 4 * e ≤ 13 * e
    omega
  refine exa_int_tr (𝒟 := 𝒢) (κ := {x : TorusSite (m * 𝒟.L) // S₁.In 0 (blockOfFine m 𝒟.L x)})
    (f := Subtype.val) (f' := fun k => S₁.F k.1) Subtype.val_injective
    (fun k l h => Subtype.ext (S₁.injF k.2 l.2 h)) (hpsd m) (hpsd m')
    (fun k l => exa_Sim.exa_winCov (S := S₂) (P := ∅) (P' := ∅) (fun s z _ _ => by simp) (hD4 _ k.2) (hD4 _ l.2))
    (hGm.comp measurable_snd) fun ω ω' _ h2 => ?_
  exact hGG _ _ fun x hx a => h2 ⟨x, hx⟩ a

/-! ### 4. The reference torus -/

/-- Side of the reference torus of a family. -/
noncomputable def planePer (𝒟 : VacData M σ) (A : Finset (LatticeSite × LocIdx 𝒟.L)) : ℕ :=
  2 ^ 12 * (𝒟.R' + 1) + 4 * ∑ i ∈ A, ∑ j ∈ A, (latDistNat i.1 j.1 + 𝒟.R')

instance (A : Finset (LatticeSite × LocIdx 𝒟.L)) : NeZero (𝒟.planePer A) := ⟨by unfold planePer; positivity⟩

lemma planePer_ge (A : Finset (LatticeSite × LocIdx 𝒟.L)) :
    (∀ i ∈ A, ∀ j ∈ A, 4 * (latDistNat i.1 j.1 + 𝒟.R') ≤ 𝒟.planePer A) ∧ 2 ^ 12 * (𝒟.R' + 1) ≤ 𝒟.planePer A := by
  refine ⟨fun i hi j hj => ?_, Nat.le_add_right _ _⟩
  have h1 : latDistNat i.1 j.1 + 𝒟.R' ≤ ∑ j ∈ A, (latDistNat i.1 j.1 + 𝒟.R') :=
    Finset.single_le_sum (f := fun j : LatticeSite × LocIdx 𝒟.L => latDistNat i.1 j.1 + 𝒟.R')
      (fun _ _ => Nat.zero_le _) hj
  have h2 : ∑ j ∈ A, (latDistNat i.1 j.1 + 𝒟.R') ≤ ∑ i ∈ A, ∑ j ∈ A, (latDistNat i.1 j.1 + 𝒟.R') :=
    Finset.single_le_sum (f := fun i : LatticeSite × LocIdx 𝒟.L => ∑ j ∈ A, (latDistNat i.1 j.1 + 𝒟.R'))
      (fun _ _ => Nat.zero_le _) hi
  unfold planePer; omega

/-- A configuration on the reference torus that agrees with `q` near the family. -/
noncomputable def planeCfg (𝒟 : VacData M σ) (A : Finset (LatticeSite × LocIdx 𝒟.L)) (q : LatticeSite → M.G) :
    TorusConfig M (𝒟.planePer A) := fun Y =>
  if h : ∃ a ∈ famBall A 𝒟.R', torMap (projTorus (𝒟.planePer A) (0, 0)) a = Y then q h.choose else 1

/-- Couplings on the reference torus. -/
noncomputable def planeLam (𝒟 : VacData M σ) (A : Finset (LatticeSite × LocIdx 𝒟.L))
    (lam : LatticeSite × LocIdx 𝒟.L → ℝ) (i : StepModel.VacIdx (𝒟.planePer A) 𝒟.L) : ℝ :=
  if h : ∃ j ∈ A, 𝒟.placeAt (𝒟.planePer A) (projTorus (𝒟.planePer A) (0, 0)) j = i then lam h.choose else 0

/-- Means of families as functions on `ℤ²`. -/
noncomputable def planeMean (𝒟 : VacData M σ) (A : Finset (LatticeSite × LocIdx 𝒟.L))
    (lam : LatticeSite × LocIdx 𝒟.L → ℝ) (q : LatticeSite → M.G) : ℝ :=
  famMean (𝒟.model.law (𝒟.planePer A)) (𝒟.cutV (𝒟.planePer A) (𝒟.planeCfg A q)) (𝒟.planeLam A lam)
    (A.image (𝒟.placeAt (𝒟.planePer A) (projTorus (𝒟.planePer A) (0, 0))))

/-- Sites near the family are different on a torus of large side. -/
lemma famBall_injOn {A : Finset (LatticeSite × LocIdx 𝒟.L)} {n : ℕ}
    (hA : ∀ i ∈ A, ∀ j ∈ A, 4 * (latDistNat i.1 j.1 + 𝒟.R') ≤ n) (hn : 2 ^ 12 * (𝒟.R' + 1) ≤ n) (o : TorusSite n)
    {a b : LatticeSite} (ha : a ∈ famBall A 𝒟.R') (hb : b ∈ famBall A 𝒟.R') (h : torMap o a = torMap o b) : a = b := by
  obtain ⟨i, hi, hia⟩ := mem_famBall.mp ha
  obtain ⟨j, hj, hjb⟩ := mem_famBall.mp hb
  refine projTorus_inj (m := n) (add_left_cancel h) ?_
  have h1 := hA i hi j hj
  have h2 := latDistNat_triangle a i.1 b
  have h3 := latDistNat_triangle i.1 j.1 b
  rw [latDistNat_symm a i.1] at h2
  omega

/-- **The means are functions on `ℤ²`.** -/
theorem isPlane_of_nums {ch : LieChart M 𝒟.T} (hD : 𝒟.PlaneNums ch) : 𝒟.IsPlane 𝒟.planeMean where
  loc A lam q q' h := by
    have h1 : 𝒟.planeCfg A q = 𝒟.planeCfg A q' := by
      funext Y
      unfold planeCfg
      by_cases hY : ∃ a ∈ famBall A 𝒟.R', torMap (projTorus (𝒟.planePer A) (0, 0)) a = Y
      · rw [dite_eq_left hY, dite_eq_left hY]
        obtain ⟨j, hj, hja⟩ := mem_famBall.mp hY.choose_spec.1
        exact h j hj _ hja
      · rw [dite_eq_right hY, dite_eq_right hY]
    unfold planeMean
    rw [h1]
  eq m _ o A hA hm lam lam' hlam V := by
    obtain ⟨hN, hN'⟩ := 𝒟.planePer_ge A
    have ho : projTorus m (liftSite o) = o := projTorus_lift m o
    have h1 := famMean_tr hD (m := m) (m' := 𝒟.planePer A) (liftSite o) (0, 0) A hA hN hm hN' (lam := lam)
      (lam' := 𝒟.planeLam A lam') (fun j hj => ?_) (V := V) (V' := 𝒟.planeCfg A (anchoredCfg V o))
      (fun j hj x hx => ?_)
    · rw [ho] at h1
      exact h1
    · rw [ho, hlam j hj]
      have hex : ∃ k ∈ A, 𝒟.placeAt (𝒟.planePer A) (projTorus (𝒟.planePer A) (0, 0)) k =
          𝒟.placeAt (𝒟.planePer A) (projTorus (𝒟.planePer A) (0, 0)) j := ⟨j, hj, rfl⟩
      unfold planeLam
      rw [dite_eq_left hex]
      have h2 := hex.choose_spec
      have h3 := congrArg (StepModel.vacAnchor (𝒟.planePer A)) h2.2
      unfold placeAt at h3 h2
      rw [vacAnchor_placeIdx, vacAnchor_placeIdx] at h3
      have h4 : ∀ k ∈ A, k.1 ∈ famBall A 𝒟.R' := fun k hk => mem_famBall.mpr ⟨k, hk, by simp [latDistNat]⟩
      have h5 := famBall_injOn hN hN' _ (h4 _ h2.1) (h4 _ hj) h3
      have h6 := h2.2
      rw [h3] at h6
      exact congrArg lam' (Prod.ext h5 (placeIdx_injective _ h6)).symm
    · rw [ho]
      have hx' : x ∈ famBall A 𝒟.R' := mem_famBall.mpr ⟨j, hj, hx⟩
      have hex : ∃ a ∈ famBall A 𝒟.R', torMap (projTorus (𝒟.planePer A) (0, 0)) a =
          torMap (projTorus (𝒟.planePer A) (0, 0)) x := ⟨x, hx', rfl⟩
      unfold planeCfg
      rw [dite_eq_left hex, famBall_injOn hN hN' _ hex.choose_spec.1 hx' hex.choose_spec.2]
      rfl

end VacData

/-! ### 5. The regime -/

/-- The window covariance is positive semidefinite in the regime. -/
theorem gas_psd (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (K : O4Consts) (d0 : ℝ) {σ : ℝ} :
    VacRegime M hM T K d0 σ fun 𝒟 _ => ∀ (ch : LieChart M 𝒟.T) (m : ℕ) [NeZero m],
      ((𝒟.gas ch).winCov m ∅).PosSemidef := by
  have hm := K.m_op_pos
  obtain ⟨L₀, hL₀⟩ := exists_nat_ge (1350 * K.C_hist / K.m_op ^ 2)
  refine VacRegime.of_frame L₀ fun fr hfr B hB => ⟨0, 0, fun Cadm P _ hP ε _ => ?_⟩
  have hK := hfr.consts
  have hop : fr.fam.m_op = K.m_op := hK.1
  have hhc : fr.fam.C_hist = K.C_hist := hK.2.2.2.2.2.1
  have hLpos : (0 : ℝ) < fr.L := Nat.cast_pos.mpr (NeZero.pos fr.L)
  have hL : 6 ≤ fr.L := le_trans (by norm_num) hfr.L_16
  have hhist : fr.fam.C_hist / (fr.fam.m_op ^ 2 * (fr.L : ℝ)) ≤ 1 / 1350 := by
    rw [hop, hhc, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : 1350 * K.C_hist / K.m_op ^ 2 ≤ fr.L := hL₀.trans (by exact_mod_cast hfr.L_le)
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (exa_rangeMin fr.fam)
  filter_upwards [nums_of_frame (σ := σ) hfr hB Cadm hP, eventually_le_levelRad (1000 * n₀ : ℕ)] with
    H' hnum hrad h b lists lists' al ka hD
  have hN := hnum h b lists lists' al ka hD
  set 𝒟 := fr.data Cadm P H' h b lists lists' al ka
  intro ch m _
  have hr : 1000 * n₀ ≤ 𝒟.R := (by exact_mod_cast hrad : 1000 * n₀ ≤ 𝒟.R').trans hN.R'_le
  have h1 : exa_rangeMin fr.fam ≤ (kernelRange 𝒟.R : ℝ) := by
    refine hn₀.trans ?_
    have : n₀ ≤ kernelRange 𝒟.R := by unfold kernelRange; omega
    exact_mod_cast this
  exact GasData.exa_winCov_psd (𝒟.gas ch) m hL hhist h1 ∅

/-- The radius of the output level is smaller. -/
theorem regime_rad (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (K : O4Consts) (d0 : ℝ) {σ : ℝ} :
    VacRegime M hM T K d0 σ fun 𝒟 _ => 𝒟.R' ≤ 𝒟.R := by
  refine VacRegime.of_frame 0 fun fr hfr B hB => ⟨0, 0, fun Cadm P _ hP ε _ => ?_⟩
  filter_upwards [nums_of_frame (σ := σ) hfr hB Cadm hP] with H' hnum h b lists lists' al ka hD
  exact (hnum h b lists lists' al ka hD).R'_le

/-- Translations and changes of the period carry the vertices of a family along, and the covariance on the sites that
they read. So the means are functions on `ℤ²`. -/
theorem letter_plane (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (K : O4Consts)
    (d0 : ℝ) {σ : ℝ} (hσ : 0 < σ) : VacRegime M hM T K d0 σ fun 𝒟 _ =>
      ∃ pm, 𝒟.IsPlane pm := by
  refine ((VacData.gas_scales (hM := hM) (T := T) (K := K) (d0 := d0)).and ((regime_loc M hM T hT K d0).and
    ((gas_psd M hM T K d0).and ((letter_meas M hM T hT K d0 hσ).and (regime_rad M hM T K d0))))).mono ?_
  rintro 𝒟 ε - ⟨hsc, ⟨hTe, hinv, hwt, hR⟩, hpsd, hmeas, hR'⟩
  obtain ⟨ch⟩ := exists_lieChart hTe
  exact ⟨_, VacData.isPlane_of_nums (ch := ch) ⟨hsc ch, hinv, hwt, hR, hR', fun m _ => hpsd ch m, hmeas⟩⟩

end PCMMassGap
