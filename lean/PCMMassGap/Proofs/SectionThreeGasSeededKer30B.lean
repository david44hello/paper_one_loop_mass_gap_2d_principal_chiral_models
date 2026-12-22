-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededSwap30B
public import PCMMassGap.Proofs.SectionThreeGasSeededPath30B
public import PCMMassGap.Proofs.SectionThreeGasSeededMoment30B
public import PCMMassGap.Proofs.SectionThreeGasSeededInt30B
public import PCMMassGap.Proofs.SectionThreeGasSeededOff30B
import Mathlib

/-!
# Section 3, families with seeds: the integrand with fixed spins on the attached sites

The integrand `seeKer` has eight normalized derivatives in the output spins at every value of the integration
variables. All powers of `1/g` are collected in one power of `exp p`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory ProbabilityTheory Classical

/-- The three groups of rates against one power of `e s`. -/
lemma see_rate_arith {e B s f g a q N : ℝ} (k₁ k₂ k₃ : ℕ) {r : ℕ} (he4 : 4 ≤ e) (hB1 : 1 ≤ B) (hs1 : 1 ≤ s)
    (hf1 : 1 ≤ f) (hg1 : 1 ≤ g) (hBe : B ≤ (e * s) ^ 8) (ha0 : 0 ≤ a) (ha : a ≤ e * s) (hq0 : 0 ≤ q) (hq : q ≤ s)
    (hN0 : 0 ≤ N) (hN : N ≤ s) (hr : r ≤ 8) :
    ((e * B * a) ^ k₁ * g + ((e * B * q) ^ k₂ + N * ((e * B * s) ^ k₃ * f))) ^ r ≤
      (e * s) ^ (9 * (8 * (2 * k₁ + k₂ + k₃ + 2))) * (f ^ 8 * g ^ 8) := by
  have he1 : 1 ≤ e := by linarith
  have he0 : 0 ≤ e := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hf0 : 0 ≤ f := by linarith
  have hg0 : 0 ≤ g := by linarith
  have heB : 1 ≤ e * B := one_le_mul_of_one_le_of_one_le he1 hB1
  obtain ⟨big, hbig⟩ : ∃ big, big = e * B * s := ⟨_, rfl⟩
  have hbig1 : 1 ≤ big := hbig ▸ one_le_mul_of_one_le_of_one_le heB hs1
  have hbig0 : 0 ≤ big := by linarith
  have hebig : e ≤ big := by
    rw [hbig, mul_assoc]; exact le_mul_of_one_le_right he0 (one_le_mul_of_one_le_of_one_le hB1 hs1)
  have hsbig : s ≤ big := by rw [hbig]; exact le_mul_of_one_le_left hs0 heB
  have hbigle : big ≤ (e * s) ^ 9 := by
    calc big = (e * s) * B := by rw [hbig]; ring
      _ ≤ (e * s) * (e * s) ^ 8 := mul_le_mul_of_nonneg_left hBe (mul_nonneg he0 hs0)
      _ = _ := by ring
  obtain ⟨k', hk'⟩ : ∃ k', k' = 2 * k₁ + k₂ + k₃ + 1 := ⟨_, rfl⟩
  have hfg : ∀ j ≤ k', ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ f → y ≤ g → big ^ j * (x * y) ≤ big ^ k' * (f * g) := by
    intro j hj x y hx hy hxf hyg
    exact mul_le_mul (pow_le_pow_right₀ hbig1 hj) (mul_le_mul hxf hyg hy hf0) (mul_nonneg hx hy)
      (pow_nonneg hbig0 _)
  have h1 : (e * B * a) ^ k₁ * g ≤ big ^ k' * (f * g) := by
    have h2 : e * B * a ≤ big ^ 2 := by
      calc e * B * a ≤ e * B * (e * s) := mul_le_mul_of_nonneg_left ha (mul_nonneg he0 hB0)
        _ = big * e := by rw [hbig]; ring
        _ ≤ big * big := mul_le_mul_of_nonneg_left hebig hbig0
        _ = _ := by ring
    calc (e * B * a) ^ k₁ * g ≤ (big ^ 2) ^ k₁ * g :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (mul_nonneg he0 hB0) ha0) h2 _) hg0
      _ = big ^ (2 * k₁) * (1 * g) := by rw [← pow_mul, one_mul]
      _ ≤ _ := hfg _ (by omega) 1 g zero_le_one hg0 hf1 le_rfl
  have h2 : (e * B * q) ^ k₂ ≤ big ^ k' * (f * g) := by
    calc (e * B * q) ^ k₂ ≤ big ^ k₂ := by
          rw [hbig]
          exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg he0 hB0) hq0)
            (mul_le_mul_of_nonneg_left hq (mul_nonneg he0 hB0)) _
      _ = big ^ k₂ * (1 * 1) := by ring
      _ ≤ _ := hfg _ (by omega) 1 1 zero_le_one zero_le_one hf1 hg1
  have h3 : N * ((e * B * s) ^ k₃ * f) ≤ big ^ k' * (f * g) := by
    rw [← hbig]
    calc N * (big ^ k₃ * f) ≤ big * (big ^ k₃ * f) :=
          mul_le_mul_of_nonneg_right (hN.trans hsbig) (mul_nonneg (pow_nonneg hbig0 _) hf0)
      _ = big ^ (k₃ + 1) * (f * 1) := by rw [pow_succ]; ring
      _ ≤ _ := hfg _ (by omega) f 1 hf0 zero_le_one le_rfl hg1
  have hP : 0 ≤ big ^ k' * (f * g) := mul_nonneg (pow_nonneg hbig0 _) (mul_nonneg hf0 hg0)
  have h4 : (e * B * a) ^ k₁ * g + ((e * B * q) ^ k₂ + N * ((e * B * s) ^ k₃ * f)) ≤ big ^ (k' + 1) * (f * g) := by
    calc _ ≤ 3 * (big ^ k' * (f * g)) := by linarith
      _ ≤ big * (big ^ k' * (f * g)) := mul_le_mul_of_nonneg_right (by linarith) hP
      _ = _ := by rw [pow_succ]; ring
  have h5 : 1 ≤ big ^ (k' + 1) * (f * g) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hbig1) (one_le_mul_of_one_le_of_one_le hf1 hg1)
  have h6 : 0 ≤ (e * B * a) ^ k₁ * g + ((e * B * q) ^ k₂ + N * ((e * B * s) ^ k₃ * f)) := by positivity
  calc _ ≤ (big ^ (k' + 1) * (f * g)) ^ r := pow_le_pow_left₀ h6 h4 r
    _ ≤ (big ^ (k' + 1) * (f * g)) ^ 8 := pow_le_pow_right₀ h5 hr
    _ = big ^ (8 * (2 * k₁ + k₂ + k₃ + 2)) * (f ^ 8 * g ^ 8) := by
        rw [mul_pow, mul_pow, ← pow_mul, hk']; congr 2; ring
    _ ≤ ((e * s) ^ 9) ^ (8 * (2 * k₁ + k₂ + k₃ + 2)) * (f ^ 8 * g ^ 8) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hbig0 hbigle _) (by positivity)
    _ = _ := by rw [← pow_mul]

section

variable {M : PCMGroupRep} {σ : ℝ} {K : O4Consts} {𝒟 : GasData M σ} (m : ℕ) [NeZero m]

/-- Off the closed region the integrand vanishes for all small parameters. -/
lemma see_ker_zero (h : SeeReg K 𝒟) {Γ : Finset (Atom m 𝒟.L)} {V : TorusConfig M m}
    {ω : TorusConfig M (m * 𝒟.L) × GasData.Field M m 𝒟.L} (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L)
    (hoff : ¬𝒟.SeeOnA m (𝒟.seeRd m Γ) V ω.1) {r : ℕ} (v : Fin r → TorusSite m → Fin M.dim → ℝ) :
    (fun θ : Fin r → ℝ => 𝒟.seeKer m Γ tag (moveCfg M 𝒟.T v θ V) ω) =ᶠ[𝓝 0] fun _ => 0 := by
  obtain ⟨x, hxA, hx⟩ : ∃ x ∈ 𝒟.seeRd m Γ, ¬𝒟.SeeOnA m {x} V ω.1 := by
    by_contra hcon
    push Not at hcon
    exact hoff fun x hx => hcon x hx x (Finset.mem_singleton_self x)
  have hxh : x ∉ 𝒟.hole m (patOf Γ) := (Finset.mem_filter.mp hxA).2.1
  have hb : 0 < 𝒟.b := by
    have h1 := h.b_lo
    rw [h.H_eq] at h1
    linarith [Real.exp_pos 𝒟.ell]
  filter_upwards [see_off_near m h hx v] with θ hθ
  unfold GasData.seeKer
  by_cases hW : ∀ y ∈ 𝒟.seeRd m Γ, 𝒟.seeSpin m (moveCfg M 𝒟.T v θ V) ω.1 y ∈ 𝒟.chart.W₀
  · refine mul_eq_zero_of_right _ ?_
    by_contra hne
    have h1 := see_attached h m _ _ _ _ _ hne x hxA
    rw [see_ang_fld m hb hxA hxh] at h1
    exact absurd (hθ (hW x hxA)) (not_le.mpr h1)
  · refine mul_eq_zero_of_left ?_ _
    unfold GasData.seeWgt
    rw [ite_eq_right hW]

end

section

variable (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
  (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
  (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ)

/-- The bound of the integrand: the reserve of the seeds, the sizes of the letters, and one power of `exp p` and of the load. -/
noncomputable def GasData.seeTop {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (c : ℝ) (k : ℕ)
    (Γ : Finset (Atom m 𝒟.L)) : ℝ :=
  Real.exp (-(c * 𝒟.p ^ 2 * (patOf Γ).card)) * (∏ α ∈ Γ, 𝒟.seeSize m α) *
    (Real.exp 𝒟.p * (1 + 𝒟.loadOf m Γ)) ^ k

include hM hT hd0 hd0_lt hσ in
/-- **Eight derivatives of the integrand at fixed integration variables.** -/
theorem see_ker_jet : ∃ (c : ℝ) (k : ℕ), 0 < c ∧ GasRegime M hM T ch K d0 σ fun 𝒟 =>
    ∀ (m : ℕ) [NeZero m], 𝒟.Period m → ∀ Γ : Finset (Atom m 𝒟.L), 𝒟.Adm m Γ → IsSuppConnected (𝒟.supp m) Γ →
      outInv Γ = ∅ → (∀ α ∈ Γ, 𝒟.maj m α ≠ 0) → ∀ O ∈ 𝒟.hull m Γ, ∀ (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L)
      (V : TorusConfig M m), SmallOnTorus M m (4 * 𝒟.t') (𝒟.hull m Γ) V →
      ∀ ω : TorusConfig M (m * 𝒟.L) × GasData.Field M m 𝒟.L,
        C8Bound M 𝒟.T (fun x => (torusSiteDist m O x : ℝ)) 𝒟.t' {V} (fun V => 𝒟.seeKer m Γ tag V ω)
          (if 𝒟.SeeOnA m (𝒟.seeRd m Γ) V ω.1 then 𝒟.seeTop m c k Γ *
            (𝒟.seeWgt m (patOf Γ) (𝒟.seeRd m Γ) V ω.1 ω.2 *
              𝒟.seeTail m Γ (𝒟.seeFld m (patOf Γ) (𝒟.seeRd m Γ) V ω.1 ω.2)) else 0) := by
  obtain ⟨k₁, h1⟩ := see_wgt_jet M hM T hT ch K hd0 hd0_lt hσ
  obtain ⟨c, k₂, hc, h2⟩ := see_core_jet M hM T hT ch K hd0 hd0_lt hσ
  obtain ⟨k₃, h3⟩ := see_atom_jet M hM T hT ch K hd0 hd0_lt hσ
  refine ⟨c, 9 * (8 * (2 * k₁ + k₂ + k₃ + 2)), hc, ?_⟩
  refine (((h1.and h2).and h3).and ((see_reg hT).and (see_dom M hM T hT ch K))).mono ?_
  rintro 𝒟 ⟨⟨⟨h1, h2⟩, h3⟩, hreg, hdom⟩ m _ hm Γ hAdm hconn hout hlive O hO tag V hV ω
  intro r v hv q hq
  obtain rfl : q = V := hq
  by_cases hon : 𝒟.SeeOnA m (𝒟.seeRd m Γ) q ω.1
  swap
  · rw [ite_eq_right hon]
    have hz := SeeJet.of_zero (see_ker_zero m hreg tag hon v) (le_refl (0 : ℝ)) (le_refl (0 : ℝ))
    exact ⟨hz.1, fun hr => (hz.abs_mixed_le hr).trans (by rw [zero_mul])⟩
  rw [ite_eq_left hon]
  -- scales
  have hell : 100 ≤ 𝒟.ell := hreg.ell_ge
  have hRp : (𝒟.R : ℝ) ^ 8 ≤ 𝒟.p := by
    calc (𝒟.R : ℝ) ^ 8 ≤ (𝒟.ell ^ 3) ^ 8 := by
          refine pow_le_pow_left₀ (Nat.cast_nonneg _) (hreg.R_hi.trans ?_) 8
          nlinarith [sq_nonneg 𝒟.ell]
      _ = 𝒟.ell ^ 24 := by ring
      _ ≤ 𝒟.ell ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ 𝒟.p := hreg.p_lo
  have hR1 : (1 : ℝ) ≤ 𝒟.R := by nlinarith [hreg.R_lo]
  have hpe : 𝒟.p + 1 ≤ Real.exp 𝒟.p := Real.add_one_le_exp _
  have hR2 : (𝒟.R : ℝ) ^ 2 ≤ (𝒟.R : ℝ) ^ 8 := pow_le_pow_right₀ hR1 (by norm_num)
  have hR6 : (𝒟.R : ℝ) ^ 6 ≤ (𝒟.R : ℝ) ^ 8 := pow_le_pow_right₀ hR1 (by norm_num)
  set s : ℝ := 1 + (𝒟.loadOf m Γ : ℝ) with hs
  have hs1 : 1 ≤ s := by have := Nat.cast_nonneg (α := ℝ) (𝒟.loadOf m Γ); linarith
  set e : ℝ := Real.exp 𝒟.p with he
  have he1 : 1 ≤ e := by have := pow_nonneg (Nat.cast_nonneg (α := ℝ) 𝒟.R) 8; linarith
  have he4 : 4 ≤ e := by
    have := one_le_pow₀ hR1 (n := 8)
    have h100 : (100 : ℝ) ≤ 𝒟.p := (hell.trans (le_self_pow₀ (by linarith) (by norm_num))).trans hreg.p_lo
    linarith
  set B : ℝ := (1 + (𝒟.R : ℝ) ^ 2 * s) ^ 8 with hB
  have hBase : 1 + (𝒟.R : ℝ) ^ 2 * s ≤ e * s := by
    have h4 : (1 + (𝒟.R : ℝ) ^ 2) * s ≤ e * s := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith
  have hBase0 : 0 ≤ 1 + (𝒟.R : ℝ) ^ 2 * s := by positivity
  have hB1 : 1 ≤ B := one_le_pow₀ (by nlinarith [sq_nonneg (𝒟.R : ℝ)])
  have hBe : B ≤ (e * s) ^ 8 := pow_le_pow_left₀ hBase0 hBase 8
  -- the directions
  have hmove : 𝒟.SeeMoveOk m (𝒟.hull m Γ) q B v := by
    refine ⟨hB1, hV, fun j Y hY => (hv j Y).trans ?_⟩
    have ht' : 0 ≤ 𝒟.t' := by
      have := hreg.t_le
      have h5 : 0 ≤ 𝒟.t := by rw [hreg.t_eq]; exact mul_nonneg (Real.exp_pos _).le (by nlinarith)
      linarith
    refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ ht') 2
    refine pow_le_pow_left₀ (by positivity) ?_ 8
    have := GasData.see_hull_dist 𝒟 m hreg hm hconn hlive O hO Y hY
    linarith
  set Pt := patOf Γ with hPt
  set A := 𝒟.seeRd m Γ with hA
  set Z' := 𝒟.seeFld m Pt A q ω.1 ω.2 with hZ'
  have hAh : ∀ x ∈ A, x ∉ 𝒟.hole m Pt := fun x hx => (Finset.mem_filter.mp hx).2.1
  have hnoout : ∀ e, (.inr (.inr e) : Seed m 𝒟.L) ∉ Pt := fun e he => by
    have h6 : e ∈ outInv Γ := Finset.mem_biUnion.mpr ⟨_, (Finset.mem_filter.mp he).2, Finset.mem_singleton_self e⟩
    rw [hout] at h6; exact absurd h6 (Finset.notMem_empty e)
  -- the three groups of factors
  have j1 := h1 m hm (𝒟.hull m Γ) q B r v hmove Pt A ω.1 ω.2 hAh (fun x hx => GasData.see_rd_interior 𝒟 m hreg hm hx) hon
  have j2 := h2 m hm (𝒟.hull m Γ) q B r v hmove Pt (covBonds Γ) A ω.1 ω.2 tag hnoout hAh
    (fun x hx hxh => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxh, Or.inl hx⟩)
    (fun x hx => GasData.see_near_interior 𝒟 m hreg hm hx) hon
  have j3 := fun α (hα : α ∈ Γ) => h3 m hm Γ hAdm hout q B r v hmove ω.1 ω.2 tag hon α hα (hlive α hα)
  obtain ⟨M₁, -, hM₁⟩ := hdom m hm Γ hlive
  have hw0 : 0 ≤ 𝒟.seeWgt m Pt A q ω.1 ω.2 := (hM₁ q ω.1 ω.2 hon).1
  set f : ℝ := 1 + 𝒟.seeFldOn m (𝒟.hull m Γ) Z' with hf
  set g : ℝ := 1 + 𝒟.seeScore m Pt A Z' with hg
  have hf1 : 1 ≤ f := by
    have : 0 ≤ 𝒟.seeFldOn m (𝒟.hull m Γ) Z' := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hg1 : 1 ≤ g := by
    have : 0 ≤ 𝒟.seeScore m Pt A Z' := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  obtain ⟨hcΓ, hcP⟩ := GasData.see_card_le_load 𝒟 m Γ
  have hcP' : 1 + (Pt.card : ℝ) ≤ s := by
    have : ((patOf Γ).card : ℝ) ≤ (𝒟.loadOf m Γ : ℝ) := by exact_mod_cast hcP
    linarith
  have hcΓ' : (Γ.card : ℝ) ≤ s := by
    have : (Γ.card : ℝ) ≤ (𝒟.loadOf m Γ : ℝ) := by exact_mod_cast hcΓ
    linarith
  have hcA : 1 + (A.card : ℝ) ≤ e * s := by
    have h8 := GasData.see_rd_card 𝒟 m hreg hm Γ
    have h9 : (𝒟.R : ℝ) ^ 6 * (1 + (𝒟.loadOf m Γ : ℝ)) ≤ 𝒟.p * s :=
      mul_le_mul_of_nonneg_right (hR6.trans hRp) (by linarith)
    have h10 : 𝒟.p * s + s ≤ e * s := by nlinarith
    linarith
  -- the product
  have hsz : ∀ α ∈ Γ, 0 ≤ 𝒟.seeSize m α * Real.exp (2 * (𝒟.growth m α * 𝒟.fieldSq m α Z')) := fun α _ =>
    mul_nonneg (see_size_nonneg hreg m α) (Real.exp_pos _).le
  have hrate0 : ∀ α ∈ Γ, 0 ≤ (e * B * s) ^ k₃ * f := fun α _ => by positivity
  have jprod := SeeJet.prod Γ j3 hsz hrate0
  have j23 := j2.mul jprod (Real.exp_pos _).le (by positivity)
  have jall := j1.mul j23 hw0 (by positivity)
  refine ⟨jall.1, fun hr => ?_⟩
  refine (jall.abs_mixed_le hr).trans ?_
  have hpow := see_rate_arith k₁ k₂ k₃ he4 hB1 hs1 hf1 hg1 hBe (by positivity : (0 : ℝ) ≤ 1 + (A.card : ℝ)) hcA
    (by positivity : (0 : ℝ) ≤ 1 + (Pt.card : ℝ)) hcP' (Nat.cast_nonneg Γ.card) hcΓ' hr
  rw [Finset.sum_const, nsmul_eq_mul]
  have hprod : ∏ α ∈ Γ, 𝒟.seeSize m α * Real.exp (2 * (𝒟.growth m α * 𝒟.fieldSq m α Z')) =
      (∏ α ∈ Γ, 𝒟.seeSize m α) * Real.exp (2 * 𝒟.seeGrowSum m Γ Z') := by
    rw [Finset.prod_mul_distrib, ← Real.exp_sum]
    unfold GasData.seeGrowSum
    rw [Finset.mul_sum]
  have hsize0 : 0 ≤ ∏ α ∈ Γ, 𝒟.seeSize m α := Finset.prod_nonneg fun α _ => see_size_nonneg hreg m α
  rw [hprod]
  calc _ ≤ 𝒟.seeWgt m Pt A q ω.1 ω.2 * (Real.exp (-(c * 𝒟.p ^ 2 * Pt.card)) * ((∏ α ∈ Γ, 𝒟.seeSize m α) *
        Real.exp (2 * 𝒟.seeGrowSum m Γ Z'))) * ((e * s) ^ (9 * (8 * (2 * k₁ + k₂ + k₃ + 2))) * (f ^ 8 * g ^ 8)) := by
        refine mul_le_mul_of_nonneg_left hpow ?_
        positivity
    _ = _ := by
        have hr : ∀ w a b c X Y : ℝ, w * (a * (b * c)) * (X * Y) = a * b * X * (w * (Y * c)) := by intros; ring
        exact hr _ _ _ _ _ _

end

end PCMMassGap
