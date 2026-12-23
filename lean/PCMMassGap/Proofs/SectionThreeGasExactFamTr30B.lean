-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactPhi30B
public import PCMMassGap.Proofs.SectionThreeGasExactChartTr30B
import Mathlib

/-!
# Section 3, the gas of one step: transport of the weight of a family along a local similarity

If all sites that a family reads are deep in the region of a local similarity, and the kernels of the tails and
the old labels are carried along, then the family and its image have the same weight (`exa_phi_tr`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

namespace exa_Sim

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m m' : ℕ} [NeZero m] [NeZero m'] (S : exa_Sim 𝒟 m m')

/-- The same maps, with the depth counted from `n`. -/
noncomputable def sh (n : ℕ) : exa_Sim 𝒟 m m' where
  s := S.s
  F := S.F
  C := S.C
  In k Y := S.In (k + n) Y
  sc := S.sc
  per := S.per
  per' := S.per'
  mono := fun h => S.exa_mono (by omega) h
  step := fun {k _ _} h hd => S.step (k := k + n) (by rwa [Nat.add_right_comm] at h) hd
  pt := fun h => S.pt (S.exa_mono (Nat.zero_le _) h)
  injC := fun h h' => S.injC (S.exa_mono (Nat.zero_le _) h) (S.exa_mono (Nat.zero_le _) h')
  surjC := fun h => S.surjC (S.exa_mono (by omega) h)
  distF := fun h h' => S.distF (S.exa_mono (Nat.zero_le _) h) (S.exa_mono (Nat.zero_le _) h')
  distC := fun h h' => S.distC (S.exa_mono (Nat.zero_le _) h) (S.exa_mono (Nat.zero_le _) h')
  addF := fun g {_} z h h' => S.addF g z (S.exa_mono (Nat.zero_le _) h) (S.exa_mono (Nat.zero_le _) h')
  addC := fun g {_} z h h' => S.addC g z (S.exa_mono (Nat.zero_le _) h) (S.exa_mono (Nat.zero_le _) h')
  kX := fun g i {_ _} h h' => S.kX g i (S.exa_mono (Nat.zero_le _) h) (S.exa_mono (Nat.zero_le _) h')
  kX' := fun g i {_ _} h h' => S.kX' g i (S.exa_mono (Nat.zero_le _) h) (S.exa_mono (Nat.zero_le _) h')
  kMf := fun g i j {_ _} h h' => S.kMf g i j (S.exa_mono (Nat.zero_le _) h) (S.exa_mono (Nat.zero_le _) h')
  kMc := fun g j {_ _} h h' => S.kMc g j (S.exa_mono (Nat.zero_le _) h) (S.exa_mono (Nat.zero_le _) h')
  prec := fun h h' => S.prec (S.exa_mono (Nat.zero_le _) h) (S.exa_mono (Nat.zero_le _) h')

variable {S}

lemma exa_sh_ok {n : ℕ} {α : Atom m 𝒟.L} (h : S.Ok α) : (S.sh n).Ok α := by
  cases α with
  | oldB x X k => exact ⟨h.fits, h.ball, h.lt, h.short⟩
  | covB x X D k g => exact ⟨⟨h.1.fits, h.1.ball, h.1.lt, h.1.short⟩, h.2⟩
  | _ => exact h

/-- **Transport of the integrand.** -/
lemma exa_G_tr (hD : exa_Reg 𝒟) {τ : ℝ} (hτ : 𝒟.t' ≤ τ) {Γ : Finset (Atom m 𝒟.L)}
    {P : Finset (Seed m 𝒟.L)} {cb : Finset (TorusBond (m * 𝒟.L))} (hinj : Set.InjOn S.at Γ)
    (hP : ∀ s ∈ P, ∀ z ∈ seedSites m 𝒟.L s, S.D 12 z) (hcb : ∀ e ∈ cb, 𝒟.inSeed m P e)
    (hin : ∀ α ∈ Γ, ∀ Y ∈ 𝒟.raw m α, S.In 9 Y) (hok : ∀ α ∈ Γ, S.Ok α)
    {V : TorusConfig M m} {V' : TorusConfig M m'} (hV : S.AgC 0 V V')
    {tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L} {tag' : TorusSite m' → Fin 𝒟.L × Fin 𝒟.L} (ht : S.AgT tag tag')
    {ω : TorusConfig M (m * 𝒟.L) × GasData.Field M m 𝒟.L} {ω' : TorusConfig M (m' * 𝒟.L) × GasData.Field M m' 𝒟.L}
    (hu : ∀ x, S.D 0 x → ω'.1 (S.F x) = ω.1 x) (hZ : ∀ x, S.D 0 x → ∀ a, ω'.2 (S.F x, a) = ω.2 (x, a)) :
    exa_G 𝒟 m' τ (P.image S.sd) (P.image S.sd) (Γ.image S.at) (cb.image S.bF) V' tag' ω' =
      exa_G 𝒟 m τ P P Γ cb V tag ω := by
  have hag : S.Ag P (P.image S.sd) V V' ω.1 ω'.1 ω.2 ω'.2 :=
    { wt := hD.wt, P := exa_cp_ag hP, V := hV, u := hu, Z := hZ }
  have hT : S.TauAg τ τ V V' := exa_tauAg hτ hV
  unfold exa_G
  rw [Finset.prod_image hinj]
  have h1 := exa_core_tr hP hag ht hD.inv hT hcb
  exact congrArg₂ (· * ·) h1 (Finset.prod_congr rfl fun α hα => exa_atomVal hag ht hD.inv hT α (hok α hα) (hin α hα))

/-- **Transport of the weight of a family.** -/
theorem exa_phi_tr (hD : exa_Reg 𝒟) (hm : 𝒟.Period m) (hm' : 𝒟.Period m') {τ : ℝ} (hτ : 𝒟.t' ≤ τ)
    {Γ : Finset (Atom m 𝒟.L)} (hadm : 𝒟.Adm m Γ) (hadm' : 𝒟.Adm m' (Γ.image S.at)) (hinj : Set.InjOn S.at Γ)
    (hpat : patOf (Γ.image S.at) = (patOf Γ).image S.sd)
    (hcb : covBonds (Γ.image S.at) = (covBonds Γ).image S.bF)
    (hin : ∀ α ∈ Γ, ∀ Y ∈ 𝒟.raw m α, S.In 16 Y) (hok : ∀ α ∈ Γ, S.Ok α)
    {V : TorusConfig M m} {V' : TorusConfig M m'} (hV : S.AgC 0 V V') :
    𝒟.phi m' τ (Γ.image S.at) V' = 𝒟.phi m τ Γ V := by
  have h0 := exa_phi_eq 𝒟 m' hD.sc τ (Γ.image S.at) V'
  have h1 := exa_phi_eq 𝒟 m hD.sc τ Γ V
  rw [ite_eq_left hadm'] at h0
  rw [ite_eq_left hadm] at h1
  refine h0.trans (Eq.trans ?_ h1.symm)
  have hPD : ∀ s ∈ patOf Γ, ∀ z ∈ seedSites m 𝒟.L s, S.D 16 z := fun s hs z hz =>
    hin _ (exa_mem_pat.1 hs) _ (Finset.mem_image_of_mem _ hz)
  refine exa_tag_tr 𝒟.spec.b_wt 𝒟.spec.hb_nonneg 𝒟.spec.hb_sum (κ := {Y : TorusSite m // S.In 0 Y})
    (c := Subtype.val) (c' := fun k => S.C k.1) Subtype.val_injective
    (fun a b hab => Subtype.ext (S.injC a.2 b.2 hab)) (vac_blk S.s) (hD.wt S.s) fun tag tag' ht => ?_
  rw [hpat, hcb]
  refine exa_int_tr (κ := {x : TorusSite (m * 𝒟.L) // S.D 4 x}) (f := Subtype.val) (f' := fun k => S.F k.1)
    Subtype.val_injective (fun a b hab => Subtype.ext (S.injF (S.exa_mono (Nat.zero_le _) a.2)
      (S.exa_mono (Nat.zero_le _) b.2) hab)) (hD.psd m _) (hD.psd m' _) (fun k l => ?_)
    (exa_G_meas' hD hm τ (patOf Γ) (patOf Γ) Γ (covBonds Γ) V tag) fun ω ω' hu hZ => ?_
  · exact exa_winCov (exa_cp_ag fun s hs z hz => S.exa_mono (by omega) (hPD s hs z hz)) k.2 l.2
  · refine exa_G_tr (S := S.sh 4) hD hτ hinj (fun s hs z hz => hPD s hs z hz) hadm.2.2.2
      (fun α hα Y hY => S.exa_mono (by omega) (hin α hα Y hY)) (fun α hα => exa_sh_ok (hok α hα)) (fun Y hY => hV Y (S.exa_mono (Nat.zero_le _) hY))
      (fun Y hY => ht ⟨Y, S.exa_mono (Nat.zero_le _) hY⟩) (fun x hx => hu ⟨x, by simpa [sh, D] using hx⟩)
      (fun x hx a => hZ ⟨x, by simpa [sh, D] using hx⟩ a)

end exa_Sim

end PCMMassGap
