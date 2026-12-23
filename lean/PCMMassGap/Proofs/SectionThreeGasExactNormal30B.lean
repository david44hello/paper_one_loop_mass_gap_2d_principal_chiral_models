-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactFitFam30B
public import PCMMassGap.Proofs.SectionThreeGasExactSpinPhi30B
import Mathlib

/-!
# Section 3, the gas of one step: atoms with a value and a short load

An atom with a nonzero value and a short load is normal: far kernel images and winding labels have loads that are
never short, and a bulk label with a value has the shape of its class.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m]

lemma exa_Rpos' (hD : exa_Reg 𝒟) : 1 ≤ 𝒟.R' := by
  have h1 := hD.sc.budget
  have h2 := hD.sc.e_pos
  omega

/-- The record of a covering label is a record of all sites that it reads. -/
lemma exa_covRead_record {X : Finset LatticeSite} {k : ℕ} (hX : LatRecord 𝒟.R X k) (g : Fin 8) :
    LatRecord 𝒟.R (exa_covRead 𝒟 X k g) k := by
  have h := hX.image_squareSym g
  have hspec := h.choose_spec
  set Z := h.choose with hZ
  have hJ : joinLat 𝒟.R (X.image (squareSym g)) k =
      Z.biUnion fun z => (latticeBall (8 * 𝒟.R)).image fun w => z + w := by
    unfold joinLat; rw [dite_eq_left h]
  have hrec : LatRecord 𝒟.R (X.image (squareSym g) ∪ joinLat 𝒟.R (X.image (squareSym g)) k) k := by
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

lemma exa_record_ball {X : Finset LatticeSite} {k : ℕ} (hX : LatRecord 𝒟.R X k) (h0 : ((0, 0) : LatticeSite) ∈ X) :
    ∀ z ∈ X, latDistNat z (0, 0) ≤ 16 * 𝒟.R * k := fun z hz =>
  (latDistNat_le_iff z (0, 0) _).1 (hX.dist_le hz h0)

variable (hD : exa_Reg 𝒟) (hm : 𝒟.Period m)
include hD hm

/-- Winding labels with a value never have a short load. -/
lemma exa_bulk_short {α : Atom m 𝒟.L} (hs : IsShort m 𝒟.R' (𝒟.load m α)) : exa_Bulk 𝒟 m α := by
  have hs1 := exa_short_le (exa_base_le_load α) hs
  cases α with
  | oldW x X =>
    by_contra hn
    have h1 : ∃ k, 𝒟.S.err.wind (m * 𝒟.L) x X k ≠ 0 := by
      by_contra h2; push Not at h2; exact hn h2
    have h2 : 𝒟.S.err.wind (m * 𝒟.L) x X (sInf {s : ℕ | 𝒟.S.err.wind (m * 𝒟.L) x X s ≠ 0}) ≠ 0 :=
      Nat.sInf_mem (s := {s : ℕ | 𝒟.S.err.wind (m * 𝒟.L) x X s ≠ 0}) h1
    exact (hD.cls.err_reg.wind_shape _ (hD.period m hm) _ _ _ h2).2.1 (exa_label_short hD hs1)
  | covW X D =>
    by_contra hn
    have h1 : ∃ k, 𝒟.S.cov.wind (m * 𝒟.L) X D k ≠ 0 := by
      by_contra h2; push Not at h2; exact hn h2
    have h2 : 𝒟.S.cov.wind (m * 𝒟.L) X D (sInf {s : ℕ | 𝒟.S.cov.wind (m * 𝒟.L) X D s ≠ 0}) ≠ 0 :=
      Nat.sInf_mem (s := {s : ℕ | 𝒟.S.cov.wind (m * 𝒟.L) X D s ≠ 0}) h1
    exact (hD.cls.cov_reg.wind_shape _ (hD.period m hm) _ _ _ h2).2.1 (exa_label_short hD hs1)
  | _ => exact trivial

/-- **An atom with a value and a short load is normal.** -/
lemma exa_normal {α : Atom m 𝒟.L} (hs : IsShort m 𝒟.R' (𝒟.load m α)) {τ : ℝ} {P : Finset (Seed m 𝒟.L)}
    {V : TorusConfig M m} {u : TorusConfig M (m * 𝒟.L)} {tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L}
    {Z : GasData.Field M m 𝒟.L} (hv : 𝒟.atomVal m τ P V u tag Z α ≠ 0) : exa_Normal 𝒟 m α := by
  have hs1 := exa_short_le (exa_base_le_load α) hs
  have hb := exa_bulk_short hD hm hs
  have hR := exa_Rpos' hD
  have hfar : ∀ {k : ℕ}, ¬IsShort m 𝒟.R' (k + (m / 𝒟.R' + 1)) := fun {k} hh => by
    unfold IsShort at hh
    have h1 := Nat.lt_div_mul_add (a := m) (b := 𝒟.R') (by omega)
    have h2 : m / 𝒟.R' * 𝒟.R' + 𝒟.R' = (m / 𝒟.R' + 1) * 𝒟.R' := by ring
    have h3 : (m / 𝒟.R' + 1) * 𝒟.R' ≤ 64 * (k + (m / 𝒟.R' + 1)) * 𝒟.R' := Nat.mul_le_mul_right _ (by omega)
    omega
  cases α with
  | inTail f J far =>
    change far = false
    by_contra hf
    rw [Bool.not_eq_false] at hf
    subst hf
    exact hfar hs1
  | outTail E J far =>
    change far = false
    by_contra hf
    rw [Bool.not_eq_false] at hf
    subst hf
    exact hfar hs1
  | oldB x X k =>
    by_cases h1 : IsShort (m * 𝒟.L) 𝒟.R k
    · by_cases h2 : 𝒟.S.err.bulk X.1 k = 0
      · exact absurd (by simp only [GasData.atomVal, h2, Pi.zero_apply, mul_zero, ite_self, neg_zero, Real.exp_zero,
          sub_self]) hv
      · obtain ⟨-, h3, -, h4⟩ := hD.cls.err_reg.bulk_shape _ _ h2
        exact ⟨h3, exa_record_ball h4 h3, h1⟩
    · exact absurd (by simp only [GasData.atomVal, ite_eq_right h1, neg_zero, Real.exp_zero, sub_self, mul_zero]) hv
  | oldW x X =>
    have h0 : ∀ k, 𝒟.S.err.wind (m * 𝒟.L) x X k = 0 := hb
    exact absurd (by simp only [GasData.atomVal, h0, Pi.zero_apply, tsum_zero, mul_zero, neg_zero, Real.exp_zero,
      sub_self]) hv
  | covB x X D k g =>
    by_cases h1 : IsShort (m * 𝒟.L) 𝒟.R k
    · by_cases h2 : 𝒟.S.cov.bulk X.1 D.1 k = 0
      · exact absurd (by simp only [GasData.atomVal, h2, Pi.zero_apply, zero_div, ite_self, mul_zero]) hv
      · obtain ⟨-, h3, -, h4, h5⟩ := hD.cls.cov_reg.bulk_shape _ _ _ h2
        exact ⟨h3, exa_record_ball (exa_covRead_record h5 g) (Finset.mem_union_left _ h3), h1, h4⟩
    · exact absurd (by simp only [GasData.atomVal, ite_eq_right h1, mul_zero]) hv
  | covW X D =>
    have h0 : ∀ k, 𝒟.S.cov.wind (m * 𝒟.L) X D k = 0 := hb
    exact absurd (by simp only [GasData.atomVal, h0, Pi.zero_apply, tsum_zero, mul_zero]) hv
  | _ => exact trivial

omit hm in
/-- Every atom of a family with a nonzero weight has a nonzero value somewhere. -/
lemma exa_phi_val {Γ : Finset (Atom m 𝒟.L)} {τ : ℝ} {V : TorusConfig M m} (hne : 𝒟.phi m τ Γ V ≠ 0)
    {α : Atom m 𝒟.L} (hα : α ∈ Γ) : ∃ u tag Z, 𝒟.atomVal m τ (patOf Γ) V u tag Z α ≠ 0 := by
  by_contra hn
  push Not at hn
  refine hne ?_
  have h1 : ∀ tag ω, exa_G 𝒟 m τ (patOf Γ) (patOf Γ) Γ (covBonds Γ) V tag ω = 0 := fun tag ω => by
    unfold exa_G
    rw [Finset.prod_eq_zero hα (hn _ _ _), mul_zero]
  rw [exa_phi_eq _ _ hD.sc]
  simp only [h1, integral_zero, mul_zero, Finset.sum_const_zero, ite_self]

/-- The atoms of a family with a nonzero weight and a short load. -/
lemma exa_fam_normal {Γ : Finset (Atom m 𝒟.L)} {τ : ℝ} {V : TorusConfig M m} (hne : 𝒟.phi m τ Γ V ≠ 0)
    (hs : IsShort m 𝒟.R' (𝒟.loadOf m Γ)) : ∀ α ∈ Γ, exa_Normal 𝒟 m α ∧ exa_Ndeg (𝒟 := 𝒟) α := by
  intro α hα
  obtain ⟨u, tag, Z, hv⟩ := exa_phi_val hD hne hα
  refine ⟨exa_normal hD hm (exa_short_le (exa_load_le hα) hs) hv, ?_⟩
  by_contra hd
  exact hv (exa_val_deg hD hm hd _ _ _ _ _ _)

end PCMMassGap
