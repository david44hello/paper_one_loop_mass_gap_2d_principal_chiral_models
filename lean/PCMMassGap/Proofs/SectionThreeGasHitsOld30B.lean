-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasHitsClass30B
public import PCMMassGap.Proofs.SectionThreeCoverMask30B
import Mathlib

/-!
# Section 3, the gas of one step: sums over the old errors and the old covering labels

* `hit_joinLat`, `hit_joinTor`: the joined support of a covering label has the record of the label.
* `hit_record`: an atom whose support comes from a record of load `s`.
* `hit_oldB`, `hit_oldW`, `hit_covB`, `hit_covW`: the sums over the four classes. The projected load is at most
  `32 s / L + 32`, so the exponent `64 s` of the class pays for it.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

/-! ### 1. Records of joined supports -/

lemma hit_joinLat {R : ℕ} {X : Finset LatticeSite} {s : ℕ} (hX : LatRecord R X s) (g : Fin 8) :
    LatRecord R (X ∪ (joinLat R (X.image (squareSym g)) s).image (squareSym (squareSymInv g))) s := by
  have h := hX.image_squareSym g
  have hspec := h.choose_spec
  set Z := h.choose with hZ
  have hJ : joinLat R (X.image (squareSym g)) s =
      Z.biUnion fun z => (latticeBall (8 * R)).image fun w => z + w := by
    unfold joinLat; rw [dite_eq_left h]
  have hrec : LatRecord R (X.image (squareSym g) ∪ joinLat R (X.image (squareSym g)) s) s := by
    refine ⟨Z, hspec.1, fun x hx => ?_, hspec.2.2⟩
    rcases Finset.mem_union.1 hx with hx | hx
    · exact hspec.2.1 x hx
    · rw [hJ] at hx
      obtain ⟨z, hz, hx⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
      refine ⟨z, hz, ?_⟩
      have := (mem_latticeBall_iff _ _).1 hw
      simpa using this
  have h2 := hrec.image_squareSym (squareSymInv g)
  rw [Finset.image_union, Finset.image_image] at h2
  have h3 : X.image (squareSym (squareSymInv g) ∘ squareSym g) = X := by
    rw [show squareSym (squareSymInv g) ∘ squareSym g = id from funext (squareSym_inv_left g), Finset.image_id]
  rwa [h3] at h2

lemma hit_joinTor {n R : ℕ} [NeZero n] {X : Finset (TorusSite n)} {s : ℕ} (hX : TorusRecord n R X s) :
    TorusRecord n R (X ∪ joinTor n R X s) s := by
  have hspec := hX.choose_spec
  have hJ : joinTor n R X s = hX.choose.biUnion fun z =>
      Finset.univ.filter fun w => torusSiteDist n z w ≤ 8 * R := by
    unfold joinTor; rw [dite_eq_left hX]
  refine ⟨hX.choose, hspec.1, fun x hx => ?_, hspec.2.2⟩
  rcases Finset.mem_union.1 hx with hx | hx
  · exact hspec.2.1 x hx
  · rw [hJ] at hx
    obtain ⟨z, hz, hx⟩ := Finset.mem_biUnion.1 hx
    exact ⟨z, hz, by rw [torusSiteDist_symm]; exact (Finset.mem_filter.1 hx).2⟩

/-! ### 2. Sums of series -/

/-- A cap on all finite sums is a cap on the sum of the series over the loads. -/
lemma hit_tsum_cap {β : Type*} [Fintype β] {f : β × ℕ → ℝ} {c : ℝ} (h0 : ∀ l, 0 ≤ f l)
    (hc : ∀ Λ : Finset (β × ℕ), ∑ l ∈ Λ, f l ≤ c) :
    (∀ b, Summable fun s => f (b, s)) ∧ ∑ b, ∑' s, f (b, s) ≤ c := by
  have hs : ∀ b, Summable fun s => f (b, s) := fun b => by
    refine summable_of_sum_le (fun s => h0 (b, s)) (c := c) fun u => ?_
    have h := hc (u.map ⟨fun s => (b, s), fun s s' h => (Prod.mk.inj h).2⟩)
    rwa [Finset.sum_map] at h
  refine ⟨hs, ?_⟩
  rw [← Summable.tsum_finsetSum fun b _ => hs b]
  refine Real.tsum_le_of_sum_le (fun s => Finset.sum_nonneg fun b _ => h0 (b, s)) fun u => ?_
  have h := hc ((Finset.univ : Finset β) ×ˢ u)
  rwa [Finset.sum_product_right] at h

/-- A polynomial in the load and the projected load are paid by the exponent of the class. -/
lemma hit_pow_exp (D s : ℕ) :
    (1 + (s : ℝ)) ^ D * (Real.exp (32 * hitA + 4) * Real.exp (19 * (s : ℝ))) ≤
      (D.factorial : ℝ) * Real.exp (32 * hitA + 10) * Real.exp (classExponent * (s : ℝ)) := by
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have h2 := Real.pow_div_factorial_le_exp (1 + (s : ℝ)) (by linarith) D
  rw [div_le_iff₀ (by positivity)] at h2
  calc _ ≤ Real.exp (1 + (s : ℝ)) * (D.factorial : ℝ) * (Real.exp (32 * hitA + 4) * Real.exp (19 * (s : ℝ))) := by
        gcongr
    _ = (D.factorial : ℝ) * Real.exp (1 + (s : ℝ) + (32 * hitA + 4) + 19 * (s : ℝ)) := by
        rw [Real.exp_add _ (19 * (s : ℝ)), Real.exp_add (1 + (s : ℝ))]; ring
    _ ≤ (D.factorial : ℝ) * Real.exp (32 * hitA + 10 + classExponent * (s : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Nat.cast_nonneg _)
        unfold classExponent; linarith
    _ = _ := by rw [Real.exp_add]; ring

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} (m : ℕ) [NeZero m]

/-- An atom whose support comes from a record of load `s`. -/
lemma hit_record (hf : 𝒟.HitFacts) {α : Atom m 𝒟.L} {U : Finset (TorusSite (m * 𝒟.L))} {s : ℕ}
    (hr : 𝒟.raw m α = U.image (blockOfFine m 𝒟.L)) (hb : 𝒟.baseLoad m α = 𝒟.projLoad s)
    (hU : TorusRecord (m * 𝒟.L) 𝒟.R U s) {x : TorusSite (m * 𝒟.L)} (hx : x ∈ U)
    (h0 : 0 ≤ 𝒟.gain m α * 𝒟.maj m α) (Y : TorusSite m) :
    𝒟.hitAt m Y α ≤ 𝒟.gain m α * 𝒟.maj m α * (Real.exp (32 * hitA + 4) * Real.exp (19 * (s : ℝ))) *
      hitW m 𝒟.R' Y (blockOfFine m 𝒟.L x) := by
  have hL18 := hf.L_ge
  obtain ⟨h1, h2⟩ := hit_record_cover (m := m) (by omega) hf.R'_ge hf.R'_le hf.R_le hU
  have hsupp : 𝒟.supp m α = Finset.univ.filter fun Y => ∃ y ∈ U.image (blockOfFine m 𝒟.L),
      torusSiteDist m y Y ≤ 𝒟.R' := by unfold supp; rw [hr]
  have hW := hit_W_pos m 𝒟.R' Y (blockOfFine m 𝒟.L x)
  unfold hitAt
  split_ifs with hY
  · rw [hsupp, Finset.mem_filter] at hY
    have hk : torusSiteDist m Y (blockOfFine m 𝒟.L x) / 𝒟.R' ≤ s + 2 := by
      rw [torusSiteDist_symm]; exact Nat.div_le_of_le_mul (h2 x hx Y hY.2).2
    have h4 := hit_one_le_W (Y := Y) (X := blockOfFine m 𝒟.L x) (r := 𝒟.R') (k := (s : ℝ) + 2)
      (by exact_mod_cast hk)
    have hload : 𝒟.load m α = 𝒟.projLoad s := by
      rw [hit_load_eq m (by rw [hsupp, hb]; exact h1), hb]
    have hexp : hitA * ((𝒟.projLoad s : ℕ) : ℝ) ≤ 32 * hitA + 17 * (s : ℝ) := by
      have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg _
      have hLr : (2 : ℝ) ^ 18 ≤ 𝒟.L := by exact_mod_cast hL18
      have h5 : ((s / 𝒟.L : ℕ) : ℝ) ≤ (s : ℝ) / 2 ^ 18 :=
        Nat.cast_div_le.trans (div_le_div_of_nonneg_left hs (by norm_num) hLr)
      unfold projLoad
      push_cast
      rw [hit_A_eq]
      linarith
    unfold hitTerm
    rw [hload]
    have h6 : Real.exp (hitA * ((𝒟.projLoad s : ℕ) : ℝ)) * Real.exp (2 * ((s : ℝ) + 2)) ≤
        Real.exp (32 * hitA + 4) * Real.exp (19 * (s : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    calc 𝒟.gain m α * 𝒟.maj m α * Real.exp (hitA * ((𝒟.projLoad s : ℕ) : ℝ))
        ≤ 𝒟.gain m α * 𝒟.maj m α * Real.exp (hitA * ((𝒟.projLoad s : ℕ) : ℝ)) *
            (Real.exp (2 * ((s : ℝ) + 2)) * hitW m 𝒟.R' Y (blockOfFine m 𝒟.L x)) :=
          le_mul_of_one_le_right (mul_nonneg h0 (Real.exp_pos _).le) h4
      _ = 𝒟.gain m α * 𝒟.maj m α * (Real.exp (hitA * ((𝒟.projLoad s : ℕ) : ℝ)) *
            Real.exp (2 * ((s : ℝ) + 2))) * hitW m 𝒟.R' Y (blockOfFine m 𝒟.L x) := by ring
      _ ≤ _ := by gcongr
  · positivity

lemma hit_at_zero {α : Atom m 𝒟.L} (h : 𝒟.maj m α = 0) (Y : TorusSite m) : 𝒟.hitAt m Y α = 0 := by
  unfold hitAt hitTerm; rw [h]; simp

/-- The site `x` belongs to the translate of a set that contains the origin. -/
lemma hit_origin_mem {n : ℕ} (x : TorusSite n) {X : Finset LatticeSite} (h : ((0, 0) : LatticeSite) ∈ X) :
    x ∈ X.image fun z => x + projTorus n z :=
  Finset.mem_image.2 ⟨(0, 0), h, by simp [projTorus]⟩

/-- The class of the state. -/
structure HitState (𝒟 : GasData M σ) (m : ℕ) [NeZero m] : Prop where
  inClass : InClass 𝒟.T 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H 𝒟.S
  norms : 𝒟.N.For 𝒟.T 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H 𝒟.S
  period : LevelPeriod M 𝒟.L 𝒟.Cadm 𝒟.H (m * 𝒟.L)

variable {m}

lemma hit_oldB (hf : 𝒟.HitFacts) (hs : 𝒟.HitState m) (Y : TorusSite m) :
    ∑ q : TorusSite (m * 𝒟.L) × LatSub (m * 𝒟.L) × Fin (m * 𝒟.L), 𝒟.hitAt m Y (.oldB q.1 q.2.1 q.2.2) ≤
      200 * (𝒟.hitEps * 𝒟.hitLam) := by
  have hH := hit_H_nonneg hf (19 / 10)
  have hR : (0 : ℝ) ≤ (𝒟.R : ℝ) ^ 𝒟.D := by positivity
  let E : LatSub (m * 𝒟.L) × Fin (m * 𝒟.L) → ℝ := fun l =>
    Real.exp (classExponent * ((l.2 : ℕ) : ℝ)) * 𝒟.N.errB (l.1.1, (l.2 : ℕ))
  have hE0 : ∀ l, 0 ≤ E l := fun l => mul_nonneg (Real.exp_pos _).le (hs.norms.errB_nonneg _)
  have hEsum : ∑ l, E l ≤ errCap 𝒟.H := by
    have hinj : Set.InjOn (fun l : LatSub (m * 𝒟.L) × Fin (m * 𝒟.L) => (l.1.1, (l.2 : ℕ)))
        (Finset.univ : Finset (LatSub (m * 𝒟.L) × Fin (m * 𝒟.L))) := by
      rintro ⟨X, s⟩ - ⟨X', s'⟩ - h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext (Subtype.ext h1) (Fin.ext h2)
    have h := hs.norms.errB_sum
      (Finset.univ.image fun l : LatSub (m * 𝒟.L) × Fin (m * 𝒟.L) => (l.1.1, (l.2 : ℕ)))
    rwa [Finset.sum_image hinj] at h
  set C := 𝒟.H ^ (19 / 10 : ℝ) * (𝒟.R : ℝ) ^ 𝒟.D * ((𝒟.D.factorial : ℝ) * Real.exp (32 * hitA + 10)) with hC
  have hC0 : 0 ≤ C := by positivity
  have hterm : ∀ x X s, 𝒟.hitAt m Y (.oldB x X s) ≤
      hitW m 𝒟.R' Y (blockOfFine m 𝒟.L x) * (C * E (X, s)) := by
    intro x X s
    have hW := hit_W_pos m 𝒟.R' Y (blockOfFine m 𝒟.L x)
    by_cases hz : 𝒟.N.errB (X.1, (s : ℕ)) = 0
    · rw [hit_at_zero m (by change _ * _ * 𝒟.N.errB (X.1, (s : ℕ)) = 0; rw [hz, mul_zero])]
      exact mul_nonneg hW.le (mul_nonneg hC0 (hE0 _))
    · have hb : 𝒟.S.err.bulk X.1 s ≠ 0 := fun h => hz (hs.norms.errB_zero _ _ h)
      obtain ⟨-, h2, -, h4⟩ := hs.inClass.err_reg.bulk_shape _ _ hb
      have h0 : 0 ≤ 𝒟.gain m (.oldB x X s) * 𝒟.maj m (.oldB x X s) := by
        change 0 ≤ 𝒟.H ^ (19 / 10 : ℝ) * ((𝒟.R : ℝ) ^ 𝒟.D * (1 + (s : ℕ) : ℝ) ^ 𝒟.D * 𝒟.N.errB (X.1, s))
        have := hs.norms.errB_nonneg (X.1, (s : ℕ))
        positivity
      have h := hit_record m hf (α := .oldB x X s)
        (U := X.1.image fun z => x + projTorus (m * 𝒟.L) z)
        (by rw [Finset.image_image]; rfl) rfl (h4.image_torus x) (hit_origin_mem x h2) h0 Y
      refine h.trans ?_
      change 𝒟.H ^ (19 / 10 : ℝ) * ((𝒟.R : ℝ) ^ 𝒟.D * (1 + (s : ℕ) : ℝ) ^ 𝒟.D * 𝒟.N.errB (X.1, s)) * _ * _ ≤ _
      have hn := hs.norms.errB_nonneg (X.1, (s : ℕ))
      have hp := hit_pow_exp 𝒟.D (s : ℕ)
      calc _ = 𝒟.H ^ (19 / 10 : ℝ) * (𝒟.R : ℝ) ^ 𝒟.D * ((1 + ((s : ℕ) : ℝ)) ^ 𝒟.D *
              (Real.exp (32 * hitA + 4) * Real.exp (19 * ((s : ℕ) : ℝ)))) * 𝒟.N.errB (X.1, s) *
              hitW m 𝒟.R' Y (blockOfFine m 𝒟.L x) := by ring
        _ ≤ 𝒟.H ^ (19 / 10 : ℝ) * (𝒟.R : ℝ) ^ 𝒟.D * ((𝒟.D.factorial : ℝ) * Real.exp (32 * hitA + 10) *
              Real.exp (classExponent * ((s : ℕ) : ℝ))) * 𝒟.N.errB (X.1, s) *
              hitW m 𝒟.R' Y (blockOfFine m 𝒟.L x) := by gcongr
        _ = _ := by simp only [E, hC]; ring
  rw [Fintype.sum_prod_type]
  calc _ ≤ ∑ x, ∑ l, hitW m 𝒟.R' Y (blockOfFine m 𝒟.L x) * (C * E l) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun l _ => hterm x l.1 l.2
    _ = (∑ x, hitW m 𝒟.R' Y (blockOfFine m 𝒟.L x)) * (C * ∑ l, E l) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ 𝒟.hitLam * 𝒟.hitEps := by
        refine mul_le_mul (hit_sum_x m hf Y) (le_trans ?_ hf.f_old)
          (mul_nonneg hC0 (Finset.sum_nonneg fun l _ => hE0 l)) hf.lam_pos.le
        exact mul_le_mul_of_nonneg_left hEsum hC0
    _ ≤ _ := by nlinarith [mul_pos hf.eps_pos hf.lam_pos]

lemma hit_oldW (hf : 𝒟.HitFacts) (hs : 𝒟.HitState m) (Y : TorusSite m) :
    ∑ q : TorusSite (m * 𝒟.L) × Finset (TorusSite (m * 𝒟.L)), 𝒟.hitAt m Y (.oldW q.1 q.2) ≤
      200 * (𝒟.hitEps * 𝒟.hitLam) := by
  have hH := hit_H_nonneg hf (19 / 10)
  have hR : (0 : ℝ) ≤ (𝒟.R : ℝ) ^ 𝒟.D := by positivity
  have hn := fun x l => hs.norms.errW_nonneg (m * 𝒟.L) x l
  let E : TorusSite (m * 𝒟.L) → Finset (TorusSite (m * 𝒟.L)) × ℕ → ℝ := fun x l =>
    Real.exp (classExponent * (l.2 : ℝ)) * 𝒟.N.errW (m * 𝒟.L) x l
  have hE0 : ∀ x l, 0 ≤ E x l := fun x l => mul_nonneg (Real.exp_pos _).le (hn x l)
  have hE := fun x => hit_tsum_cap (hE0 x) (hs.norms.errW_sum (m * 𝒟.L) hs.period x)
  set F := (𝒟.D.factorial : ℝ) * Real.exp (32 * hitA + 10) with hF
  have hF0 : 0 ≤ F := by positivity
  set C := 𝒟.H ^ (19 / 10 : ℝ) * (𝒟.R : ℝ) ^ 𝒟.D * F with hC
  have hC0 : 0 ≤ C := by positivity
  have hEt : ∀ x X, 0 ≤ ∑' s, E x (X, s) := fun x X => tsum_nonneg fun s => hE0 x (X, s)
  have hterm : ∀ x X, 𝒟.hitAt m Y (.oldW x X) ≤
      hitW m 𝒟.R' Y (blockOfFine m 𝒟.L x) * (C * ∑' s, E x (X, s)) := by
    intro x X
    have hW := hit_W_pos m 𝒟.R' Y (blockOfFine m 𝒟.L x)
    by_cases hz : ∀ s : ℕ, 𝒟.N.errW (m * 𝒟.L) x (X, s) = 0
    · rw [hit_at_zero m (by
        change _ * ∑' s : ℕ, _ * 𝒟.N.errW (m * 𝒟.L) x (X, s) = 0
        simp only [hz, mul_zero, tsum_zero])]
      exact mul_nonneg hW.le (mul_nonneg hC0 (hEt x X))
    · push Not at hz
      obtain ⟨s₁, hs₁⟩ := hz
      set A : Set ℕ := {s : ℕ | 𝒟.S.err.wind (m * 𝒟.L) x X s ≠ 0} with hA
      have hsub : ∀ s, 𝒟.N.errW (m * 𝒟.L) x (X, s) ≠ 0 → s ∈ A := fun s h h' =>
        h (hs.norms.errW_zero _ _ _ _ h')
      have hmem : sInf A ∈ A := Nat.sInf_mem ⟨s₁, hsub s₁ hs₁⟩
      obtain ⟨-, -, h3, -, h5⟩ := hs.inClass.err_reg.wind_shape _ hs.period _ _ _ hmem
      set s₀ := sInf A with hs₀
      let G : ℕ → ℝ := fun s => (1 + s : ℝ) ^ 𝒟.D * 𝒟.N.errW (m * 𝒟.L) x (X, s)
      have hG0 : ∀ s, 0 ≤ G s := fun s => mul_nonneg (by positivity) (hn x (X, s))
      have h0 : 0 ≤ 𝒟.gain m (.oldW x X) * 𝒟.maj m (.oldW x X) :=
        mul_nonneg hH (mul_nonneg hR (tsum_nonneg hG0))
      have h := hit_record m hf (α := .oldW x X) (U := X) rfl rfl h5 h3 h0 Y
      refine h.trans ?_
      change 𝒟.H ^ (19 / 10 : ℝ) * ((𝒟.R : ℝ) ^ 𝒟.D * ∑' s, G s) * _ * _ ≤ _
      set e₀ := Real.exp (32 * hitA + 4) * Real.exp (19 * (s₀ : ℝ)) with he₀
      have hpt : ∀ s, G s * e₀ ≤ F * E x (X, s) := by
        intro s
        by_cases hz : 𝒟.N.errW (m * 𝒟.L) x (X, s) = 0
        · simp only [G, E, hz, mul_zero, zero_mul, le_refl]
        · have hle : s₀ ≤ s := Nat.sInf_le (hsub s hz)
          have hle' : (s₀ : ℝ) ≤ s := by exact_mod_cast hle
          have hp := hit_pow_exp 𝒟.D s
          have he : e₀ ≤ Real.exp (32 * hitA + 4) * Real.exp (19 * (s : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
          have hnn := hn x (X, s)
          calc G s * e₀ = (1 + s : ℝ) ^ 𝒟.D * e₀ * 𝒟.N.errW (m * 𝒟.L) x (X, s) := by simp only [G]; ring
            _ ≤ (1 + s : ℝ) ^ 𝒟.D * (Real.exp (32 * hitA + 4) * Real.exp (19 * (s : ℝ))) *
                  𝒟.N.errW (m * 𝒟.L) x (X, s) := by gcongr
            _ ≤ (F * Real.exp (classExponent * (s : ℝ))) * 𝒟.N.errW (m * 𝒟.L) x (X, s) := by gcongr
            _ = _ := by simp only [E]; ring
      have hsumE : Summable fun s => F * E x (X, s) := ((hE x).1 X).mul_left F
      have hGe : (∑' s, G s) * e₀ ≤ F * ∑' s, E x (X, s) := by
        rw [← tsum_mul_right, ← tsum_mul_left]
        exact (Summable.of_nonneg_of_le (fun s => mul_nonneg (hG0 s) (by positivity)) hpt hsumE).tsum_le_tsum
          hpt hsumE
      calc _ = 𝒟.H ^ (19 / 10 : ℝ) * (𝒟.R : ℝ) ^ 𝒟.D * ((∑' s, G s) * e₀) *
              hitW m 𝒟.R' Y (blockOfFine m 𝒟.L x) := by ring
        _ ≤ 𝒟.H ^ (19 / 10 : ℝ) * (𝒟.R : ℝ) ^ 𝒟.D * (F * ∑' s, E x (X, s)) *
              hitW m 𝒟.R' Y (blockOfFine m 𝒟.L x) := by gcongr
        _ = _ := by rw [hC]; ring
  rw [Fintype.sum_prod_type]
  calc _ ≤ ∑ x, ∑ X, hitW m 𝒟.R' Y (blockOfFine m 𝒟.L x) * (C * ∑' s, E x (X, s)) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun X _ => hterm x X
    _ = ∑ x, hitW m 𝒟.R' Y (blockOfFine m 𝒟.L x) * (C * ∑ X, ∑' s, E x (X, s)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ ∑ x, hitW m 𝒟.R' Y (blockOfFine m 𝒟.L x) * 𝒟.hitEps := by
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hit_W_pos _ _ _ _).le
        exact (mul_le_mul_of_nonneg_left (hE x).2 hC0).trans hf.f_old
    _ = (∑ x, hitW m 𝒟.R' Y (blockOfFine m 𝒟.L x)) * 𝒟.hitEps := (Finset.sum_mul _ _ _).symm
    _ ≤ 𝒟.hitLam * 𝒟.hitEps := mul_le_mul_of_nonneg_right (hit_sum_x m hf Y) hf.eps_pos.le
    _ ≤ _ := by nlinarith [mul_pos hf.eps_pos hf.lam_pos]

/-- The projected load is paid by the exponent of the class. -/
lemma hit_exp_exp (s : ℕ) : Real.exp (32 * hitA + 4) * Real.exp (19 * (s : ℝ)) ≤
    Real.exp (32 * hitA + 10) * Real.exp (classExponent * (s : ℝ)) := by
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  unfold classExponent; linarith

lemma hit_covB (hf : 𝒟.HitFacts) (hs : 𝒟.HitState m) (Y : TorusSite m) :
    ∑ q : TorusSite (m * 𝒟.L) × LatSub (m * 𝒟.L) × LatInv (m * 𝒟.L) × Fin (m * 𝒟.L) × Fin 8,
      𝒟.hitAt m Y (.covB q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) ≤ 200 * (𝒟.hitEps * 𝒟.hitLam) := by
  let Q := LatSub (m * 𝒟.L) × LatInv (m * 𝒟.L) × Fin (m * 𝒟.L) × Fin 8
  let key : Q → (Finset LatticeSite × Finset LatticeBond) × ℕ := fun l => ((l.1.1, l.2.1.1), (l.2.2.1 : ℕ))
  let E : (Finset LatticeSite × Finset LatticeBond) × ℕ → ℝ := fun l =>
    (l.1.1.card : ℝ) * Real.exp (classExponent * (l.2 : ℝ)) * 𝒟.N.covB l
  have hE0 : ∀ l, 0 ≤ E l := fun l => mul_nonneg (by positivity) (hs.norms.covB_nonneg _)
  have hEsum : ∑ l : Q, E (key l) ≤ 8 * covCap 𝒟.P 𝒟.H := by
    let key' : LatSub (m * 𝒟.L) × LatInv (m * 𝒟.L) × Fin (m * 𝒟.L) →
        (Finset LatticeSite × Finset LatticeBond) × ℕ := fun l => ((l.1.1, l.2.1.1), (l.2.2 : ℕ))
    have hinj : Set.InjOn key' (Finset.univ : Finset (LatSub (m * 𝒟.L) × LatInv (m * 𝒟.L) × Fin (m * 𝒟.L))) := by
      rintro ⟨X, D, s⟩ - ⟨X', D', s'⟩ - h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      obtain ⟨h3, h4⟩ := Prod.mk.inj h1
      exact Prod.ext (Subtype.ext h3) (Prod.ext (Subtype.ext h4) (Fin.ext h2))
    have h := hs.norms.covB_sum (Finset.univ.image key')
    rw [Finset.sum_image hinj] at h
    have h8 : ∑ l : Q, E (key l) = 8 * ∑ l, E (key' l) := by
      simp only [Q, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun s _ => ?_
      simp [key, key']
    rw [h8]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  set C := Real.exp (32 * hitA + 10) with hC
  have hC0 : 0 ≤ C := (Real.exp_pos _).le
  have hterm : ∀ (x : TorusSite (m * 𝒟.L)) (l : Q), 𝒟.hitAt m Y (.covB x l.1 l.2.1 l.2.2.1 l.2.2.2) ≤
      hitW m 𝒟.R' Y (blockOfFine m 𝒟.L x) * (C * E (key l)) := by
    rintro x ⟨X, D, s, g⟩
    have hW := hit_W_pos m 𝒟.R' Y (blockOfFine m 𝒟.L x)
    dsimp only [key]
    by_cases hz : 𝒟.N.covB ((X.1, D.1), (s : ℕ)) = 0
    · rw [hit_at_zero m (by exact hz)]
      exact mul_nonneg hW.le (mul_nonneg hC0 (hE0 _))
    · have hb : 𝒟.S.cov.bulk X.1 D.1 s ≠ 0 := fun h => hz (hs.norms.covB_zero _ _ _ h)
      obtain ⟨-, h2, -, -, h4⟩ := hs.inClass.cov_reg.bulk_shape _ _ _ hb
      have hn := hs.norms.covB_nonneg ((X.1, D.1), (s : ℕ))
      have h0 : 0 ≤ 𝒟.gain m (.covB x X D s g) * 𝒟.maj m (.covB x X D s g) := mul_nonneg zero_le_one hn
      have h := hit_record m hf (α := .covB x X D s g)
        (U := (X.1 ∪ (joinLat 𝒟.R (X.1.image (squareSym g)) s).image (squareSym (squareSymInv g))).image
          fun z => x + projTorus (m * 𝒟.L) z)
        (by rw [Finset.image_image]; rfl) rfl ((hit_joinLat h4 g).image_torus x)
        (hit_origin_mem x (Finset.mem_union_left _ h2)) h0 Y
      refine h.trans ?_
      change 1 * 𝒟.N.covB ((X.1, D.1), (s : ℕ)) * _ * _ ≤ _
      have hcard : (1 : ℝ) ≤ X.1.card := by exact_mod_cast Finset.card_pos.2 ⟨_, h2⟩
      have he := hit_exp_exp (s : ℕ)
      calc _ ≤ 1 * 𝒟.N.covB ((X.1, D.1), (s : ℕ)) * (C * Real.exp (classExponent * ((s : ℕ) : ℝ))) *
              hitW m 𝒟.R' Y (blockOfFine m 𝒟.L x) := by gcongr
        _ ≤ (X.1.card : ℝ) * 𝒟.N.covB ((X.1, D.1), (s : ℕ)) *
              (C * Real.exp (classExponent * ((s : ℕ) : ℝ))) *
              hitW m 𝒟.R' Y (blockOfFine m 𝒟.L x) := by gcongr
        _ = _ := by simp only [E]; ring
  rw [Fintype.sum_prod_type]
  calc _ ≤ ∑ x, ∑ l : Q, hitW m 𝒟.R' Y (blockOfFine m 𝒟.L x) * (C * E (key l)) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun l _ => hterm x l
    _ = (∑ x, hitW m 𝒟.R' Y (blockOfFine m 𝒟.L x)) * (C * ∑ l, E (key l)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ 𝒟.hitLam * 𝒟.hitEps := by
        refine mul_le_mul (hit_sum_x m hf Y) (le_trans ?_ hf.f_cov)
          (mul_nonneg hC0 (Finset.sum_nonneg fun l _ => hE0 _)) hf.lam_pos.le
        calc _ ≤ C * (8 * covCap 𝒟.P 𝒟.H) := mul_le_mul_of_nonneg_left hEsum hC0
          _ = _ := by ring
    _ ≤ _ := by nlinarith [mul_pos hf.eps_pos hf.lam_pos]

lemma hit_covW (hf : 𝒟.HitFacts) (hs : 𝒟.HitState m) (Y : TorusSite m) :
    ∑ q : Finset (TorusSite (m * 𝒟.L)) × Finset (TorusBond (m * 𝒟.L)), 𝒟.hitAt m Y (.covW q.1 q.2) ≤
      200 * (𝒟.hitEps * 𝒟.hitLam) := by
  let Q := Finset (TorusSite (m * 𝒟.L)) × Finset (TorusBond (m * 𝒟.L))
  have hn := fun l => hs.norms.covW_nonneg (m * 𝒟.L) l
  let E : Q × ℕ → ℝ := fun l => Real.exp (classExponent * (l.2 : ℝ)) * 𝒟.N.covW (m * 𝒟.L) l
  have hE0 : ∀ l, 0 ≤ E l := fun l => mul_nonneg (Real.exp_pos _).le (hn l)
  have hE := fun x : TorusSite (m * 𝒟.L) =>
    hit_tsum_cap (f := fun l : Q × ℕ => if x ∈ l.1.1 then E l else 0) (c := covCap 𝒟.P 𝒟.H)
      (fun l => by split_ifs; exacts [hE0 l, le_rfl]) fun Λ => by
        rw [← Finset.sum_filter]; exact hs.norms.covW_sum (m * 𝒟.L) hs.period x Λ
  set C := Real.exp (32 * hitA + 10) with hC
  have hC0 : 0 ≤ C := (Real.exp_pos _).le
  have hterm : ∀ q : Q, 𝒟.hitAt m Y (.covW q.1 q.2) ≤
      ∑ x, hitW m 𝒟.R' Y (blockOfFine m 𝒟.L x) * (C * ∑' s, if x ∈ q.1 then E (q, s) else 0) := by
    rintro ⟨X, D⟩
    have hnn : ∀ x ∈ (Finset.univ : Finset (TorusSite (m * 𝒟.L))), 0 ≤ hitW m 𝒟.R' Y (blockOfFine m 𝒟.L x) *
        (C * ∑' s, if x ∈ X then E ((X, D), s) else 0) := fun x _ =>
      mul_nonneg (hit_W_pos _ _ _ _).le (mul_nonneg hC0 (tsum_nonneg fun s => by
        split_ifs; exacts [hE0 _, le_rfl]))
    by_cases hz : ∀ s : ℕ, 𝒟.N.covW (m * 𝒟.L) ((X, D), s) = 0
    · rw [hit_at_zero m (by
        change ∑' s : ℕ, 𝒟.N.covW (m * 𝒟.L) ((X, D), s) = 0
        simp only [hz, tsum_zero])]
      exact Finset.sum_nonneg hnn
    · push Not at hz
      obtain ⟨s₁, hs₁⟩ := hz
      set A : Set ℕ := {s : ℕ | 𝒟.S.cov.wind (m * 𝒟.L) X D s ≠ 0} with hA
      have hsub : ∀ s, 𝒟.N.covW (m * 𝒟.L) ((X, D), s) ≠ 0 → s ∈ A := fun s h h' =>
        h (hs.norms.covW_zero _ _ _ _ h')
      have hmem : sInf A ∈ A := Nat.sInf_mem ⟨s₁, hsub s₁ hs₁⟩
      obtain ⟨-, -, ⟨x, hx⟩, -, -, h5⟩ := hs.inClass.cov_reg.wind_shape _ hs.period _ _ _ hmem
      refine le_trans ?_ (Finset.single_le_sum hnn (Finset.mem_univ x))
      set s₀ := sInf A with hs₀
      have hW := hit_W_pos m 𝒟.R' Y (blockOfFine m 𝒟.L x)
      have h0 : 0 ≤ 𝒟.gain m (.covW X D) * 𝒟.maj m (.covW X D) :=
        mul_nonneg zero_le_one (tsum_nonneg fun s => hn _)
      have h := hit_record m hf (α := .covW X D) (U := X ∪ joinTor (m * 𝒟.L) 𝒟.R X s₀) rfl rfl
        (hit_joinTor h5) (Finset.mem_union_left _ hx) h0 Y
      refine h.trans ?_
      change 1 * (∑' s, 𝒟.N.covW (m * 𝒟.L) ((X, D), s)) * _ * _ ≤ _
      set e₀ := Real.exp (32 * hitA + 4) * Real.exp (19 * (s₀ : ℝ)) with he₀
      have hpt : ∀ s, 𝒟.N.covW (m * 𝒟.L) ((X, D), s) * e₀ ≤ C * if x ∈ X then E ((X, D), s) else 0 := by
        intro s
        rw [ite_eq_left hx]
        by_cases hz : 𝒟.N.covW (m * 𝒟.L) ((X, D), s) = 0
        · simp only [E, hz, mul_zero, zero_mul, le_refl]
        · have hle : s₀ ≤ s := Nat.sInf_le (hsub s hz)
          have hle' : (s₀ : ℝ) ≤ s := by exact_mod_cast hle
          have he : e₀ ≤ Real.exp (32 * hitA + 4) * Real.exp (19 * (s : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
          calc _ ≤ 𝒟.N.covW (m * 𝒟.L) ((X, D), s) * (C * Real.exp (classExponent * (s : ℝ))) :=
                mul_le_mul_of_nonneg_left (he.trans (hit_exp_exp s)) (hn _)
            _ = _ := by simp only [E]; ring
      have hsumE := ((hE x).1 (X, D)).mul_left C
      have hGe : (∑' s, 𝒟.N.covW (m * 𝒟.L) ((X, D), s)) * e₀ ≤
          C * ∑' s, if x ∈ X then E ((X, D), s) else 0 := by
        rw [← tsum_mul_right, ← tsum_mul_left]
        exact (Summable.of_nonneg_of_le (fun s => mul_nonneg (hn _) (by positivity)) hpt hsumE).tsum_le_tsum
          hpt hsumE
      calc _ = (∑' s, 𝒟.N.covW (m * 𝒟.L) ((X, D), s)) * e₀ * hitW m 𝒟.R' Y (blockOfFine m 𝒟.L x) := by ring
        _ ≤ (C * ∑' s, if x ∈ X then E ((X, D), s) else 0) * hitW m 𝒟.R' Y (blockOfFine m 𝒟.L x) := by gcongr
        _ = _ := by ring
  calc _ ≤ ∑ q : Q, ∑ x, hitW m 𝒟.R' Y (blockOfFine m 𝒟.L x) *
          (C * ∑' s, if x ∈ q.1 then E (q, s) else 0) := Finset.sum_le_sum fun q _ => hterm q
    _ = ∑ x, hitW m 𝒟.R' Y (blockOfFine m 𝒟.L x) *
          (C * ∑ q : Q, ∑' s, if x ∈ q.1 then E (q, s) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ ∑ x, hitW m 𝒟.R' Y (blockOfFine m 𝒟.L x) * 𝒟.hitEps := by
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hit_W_pos _ _ _ _).le
        refine (mul_le_mul_of_nonneg_left (hE x).2 hC0).trans (le_trans ?_ hf.f_cov)
        have hcc : 0 ≤ covCap 𝒟.P 𝒟.H := (Real.exp_pos _).le
        nlinarith [mul_nonneg hC0 hcc]
    _ = (∑ x, hitW m 𝒟.R' Y (blockOfFine m 𝒟.L x)) * 𝒟.hitEps := (Finset.sum_mul _ _ _).symm
    _ ≤ 𝒟.hitLam * 𝒟.hitEps := mul_le_mul_of_nonneg_right (hit_sum_x m hf Y) hf.eps_pos.le
    _ ≤ _ := by nlinarith [mul_pos hf.eps_pos hf.lam_pos]

end GasData

end PCMMassGap
