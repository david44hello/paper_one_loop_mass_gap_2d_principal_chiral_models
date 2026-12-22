-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededHard30B
import Mathlib

/-!
# Section 3, families with seeds: derivatives of the letters with an alignment profile
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical

/-! ### 1. The sites that a hard function reads -/

section Congr

variable {M : PCMGroupRep} {σ : ℝ} {K : O4Consts} {𝒟 : GasData M σ} (m : ℕ) [NeZero m]
  {q q' : TorusConfig M (m * 𝒟.L)}

/-- The mask of a fine row reads the spins within `R`. -/
lemma see_fineMask_congr (hR : 8 ≤ 𝒟.R) (hbig : ∀ k : ℕ, 𝒟.R / 4 ≤ k →
      2 * Real.sqrt (M.repDim : ℝ) ≤ 𝒟.t * Real.exp ((k : ℝ) / maskLen 𝒟.fam)) {f : FineRow m 𝒟.L}
    (h : ∀ x ∈ 𝒟.fball m (fineTurn m 𝒟.L f.1 f.2.2) 𝒟.R, q x = q' x) :
    𝒟.model.fineMask m 𝒟.t q f ↔ 𝒟.model.fineMask m 𝒟.t q' f := by
  have h1 := exa_mask_tr (M := M) (n := m * 𝒟.L) (n' := m * 𝒟.L) (fun y => y)
    (fun w => torusSiteDist (m * 𝒟.L) f.2.2 w ≤ 𝒟.R) (𝒟.R / 2) (by omega) (τ := 𝒟.t) (Rs := maskLen 𝒟.fam)
    (fun k hk => hbig k (by omega)) (W := fun y => q (fineTurn m 𝒟.L f.1 y))
    (W' := fun y => q' (fineTurn m 𝒟.L f.1 y)) f.2.2 (decide (f.2.1 = 3)) (fun w hw => by omega)
    (fun w hw => ⟨w, hw, rfl⟩) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) fun w hw => by
      refine (h _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)).symm
      rw [exa_Sim.exa_dist_turnF]; exact hw
  unfold StepModel.fineMask
  exact (iff_of_eq (congrArg (· = true) h1)).symm

lemma see_latGate_congr {Pt : Finset (Seed m 𝒟.L)} {x : TorusSite (m * 𝒟.L)} {X : Finset LatticeSite}
    (h : ∀ z ∈ X, anchoredCfg q x z = anchoredCfg q' x z) : 𝒟.latGate m Pt q x X = 𝒟.latGate m Pt q' x X := by
  unfold GasData.latGate
  rw [exa_latCut_congr h]
  simp only [exa_goodOn_congr h]

lemma see_torGate_congr {Pt : Finset (Seed m 𝒟.L)} {X : Finset (TorusSite (m * 𝒟.L))}
    (h : ∀ x ∈ X, q x = q' x) : 𝒟.torGate m Pt q X = 𝒟.torGate m Pt q' X := by
  have h1 : ∀ e : TorusBond (m * 𝒟.L), bondEnd1 e ∈ X → bondEnd2 e ∈ X →
      torusBondChord M (m * 𝒟.L) q e = torusBondChord M (m * 𝒟.L) q' e := fun e he1 he2 => by
    show M.chordDist (q (bondEnd1 e)) (q (bondEnd2 e)) = M.chordDist (q' (bondEnd1 e)) (q' (bondEnd2 e))
    rw [h _ he1, h _ he2]
  have h2 : GoodOnTorus M (m * 𝒟.L) 𝒟.t X q ↔ GoodOnTorus M (m * 𝒟.L) 𝒟.t X q' :=
    forall_congr' fun e => forall_congr' fun he1 => forall_congr' fun he2 => by rw [h1 e he1 he2]
  have h3 : torCut M (m * 𝒟.L) 𝒟.t X q = torCut M (m * 𝒟.L) 𝒟.t X q' :=
    Finset.prod_congr rfl fun e he => by rw [h1 e (Finset.mem_filter.mp he).2.1 (Finset.mem_filter.mp he).2.2]
  unfold GasData.torGate
  rw [h3]; simp only [h2]

/-- **A hard function reads the attached sites only.** -/
theorem see_hard_congr (h : SeeReg K 𝒟) (hbig : ∀ k : ℕ, 𝒟.R / 4 ≤ k →
      2 * Real.sqrt (M.repDim : ℝ) ≤ 𝒟.t * Real.exp ((k : ℝ) / maskLen 𝒟.fam))
    (hper : LevelPeriod M 𝒟.L 𝒟.Cadm 𝒟.H (m * 𝒟.L)) (Pt : Finset (Seed m 𝒟.L)) {α : Atom m 𝒟.L}
    (hq : ∀ x ∈ 𝒟.seeAtt m α, q x = q' x) : 𝒟.seeHard m Pt q α = 𝒟.seeHard m Pt q' α := by
  have hR8 : 8 ≤ 𝒟.R := by
    have h1 := h.R_lo
    have h2 := h.ell_ge
    have h3 : (8 : ℝ) ≤ 𝒟.R := by nlinarith
    exact_mod_cast h3
  cases α with
  | inTail f J far =>
    have hm := see_fineMask_congr m hR8 hbig (f := f) (q := q) (q' := q') fun x hx =>
      hq x (Finset.mem_union_right _ hx)
    have hp : GasData.pairPart ((𝒟.tailModels m far).1.kerX m f.2) ((𝒟.tailModels m far).2.kerX m f.2)
        (fineTurn m 𝒟.L f.1) (fun y => M.ρ (q (fineTurn m 𝒟.L f.1 y))) J =
        GasData.pairPart ((𝒟.tailModels m far).1.kerX m f.2) ((𝒟.tailModels m far).2.kerX m f.2)
        (fineTurn m 𝒟.L f.1) (fun y => M.ρ (q' (fineTurn m 𝒟.L f.1 y))) J := by
      unfold GasData.pairPart
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
      split_ifs with hyz
      · have h1 : fineTurn m 𝒟.L f.1 y ∈ J := by rw [← hyz]; exact Finset.mem_insert_self _ _
        have h2 : fineTurn m 𝒟.L f.1 z ∈ J := by
          rw [← hyz]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [hq _ (Finset.mem_union_left _ h1), hq _ (Finset.mem_union_left _ h2)]
      · rfl
    simp only [GasData.seeHard, GasData.inTailAt]
    rw [hp]; simp only [hm]
  | theta x =>
    have h1 : ∀ z, latDistNat z (0, 0) ≤ 1 → anchoredCfg q x z = anchoredCfg q' x z := fun z hz =>
      hq _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (exa_Sim.exa_near_shift x z).trans hz⟩)
    simp only [GasData.seeHard]
    rw [see_latGate_congr m fun z hz => h1 z (exa_mem_ball.mp hz), exa_compS_congr 𝒟.T le_rfl h1]
  | oldB x X s =>
    have h1 : ∀ z ∈ X.1, anchoredCfg q x z = anchoredCfg q' x z := fun z hz =>
      hq _ (Finset.mem_image_of_mem _ hz)
    simp only [GasData.seeHard]
    rw [see_latGate_congr m h1, h.state.err_reg.bulk_local X.1 s _ _ h1]
  | oldW x X =>
    simp only [GasData.seeHard]
    rw [see_torGate_congr m (X := X) hq]
    simp only [fun s => h.state.err_reg.wind_local (m * 𝒟.L) hper x X s q q' hq]
  | covB x X D s g =>
    have h1 : ∀ z ∈ X.1, anchoredCfg q x z = anchoredCfg q' x z := fun z hz =>
      hq _ (Finset.mem_image_of_mem _ hz)
    simp only [GasData.seeHard]
    rw [h.state.cov_reg.bulk_local X.1 D.1 s _ _ h1]
  | covW X D =>
    simp only [GasData.seeHard]
    exact tsum_congr fun s => h.state.cov_reg.wind_local (m * 𝒟.L) hper X D s q q' hq
  | _ => rfl

/-- With the new field the spins on `A` are the given ones. -/
lemma see_spins_fld (hb : 0 < 𝒟.b) {Pt : Finset (Seed m 𝒟.L)} {A : Finset (TorusSite (m * 𝒟.L))}
    {x : TorusSite (m * 𝒟.L)} (hx : x ∈ 𝒟.hole m Pt ∨ x ∈ A) (V : TorusConfig M m)
    (u : TorusConfig M (m * 𝒟.L)) (Z : GasData.Field M m 𝒟.L)
    (hW : x ∈ A → 𝒟.seeSpin m V u x ∈ 𝒟.chart.W₀) :
    𝒟.spins m Pt V u (𝒟.seeFld m Pt A V u Z) x = u x := by
  unfold GasData.spins
  by_cases hxh : x ∈ 𝒟.hole m Pt
  · rw [ite_eq_left hxh]
  · have hxA : x ∈ A := hx.resolve_left hxh
    rw [ite_eq_right hxh, see_ang_fld m hb hxA hxh, (𝒟.chart.exp_psi _ (hW hxA)).2]
    unfold GasData.seeSpin
    rw [inv_mul_cancel_right]

end Congr

/-! ### 2. The cutoff of an angle -/

/-- The cutoff of one angle has rates that do not depend on its scale. -/
theorem see_cut_jet (d : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {r : ℕ} {f : (Fin r → ℝ) → Fin d → ℝ} {ρ D : ℝ}, 0 < ρ →
    SeeJet f (4 * ρ) D → 0 ≤ D → ‖f 0‖ ≤ 4 * ρ → SeeJet (fun θ => StepModel.angleCut ρ (f θ)) 1 (C * D) := by
  have hsm : ContDiff ℝ 8 (StepModel.angleCut (d := d) 1) := by
    unfold StepModel.angleCut
    refine Real.smoothTransition.contDiff.comp (contDiff_const.sub (ContDiff.div_const ?_ _))
    exact ContDiff.sum fun a _ => by fun_prop
  obtain ⟨C, hC0, hC⟩ := see_comp_compact isOpen_univ hsm.contDiffOn
    (isCompact_closedBall (0 : Fin d → ℝ) 4) (Set.subset_univ _)
  refine ⟨1 + (C + 1) * (40320 * 5), by nlinarith, fun {r f ρ D} hρ hf hD h0 => ?_⟩
  have h1 : (fun θ => StepModel.angleCut ρ (f θ)) = fun θ => StepModel.angleCut 1 (ρ⁻¹ • f θ) := by
    funext θ
    unfold StepModel.angleCut
    congr 2
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [one_pow, div_one, inv_pow, div_eq_inv_mul]
  have h2 : SeeJet (fun θ => ρ⁻¹ • f θ) 4 D := by
    have h3 := hf.clm (ρ⁻¹ • ContinuousLinearMap.id ℝ (Fin d → ℝ)) (c := ρ⁻¹) (by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hρ).le]
      exact mul_le_of_le_one_right (inv_pos.mpr hρ).le ContinuousLinearMap.norm_id_le)
    have h4 : ρ⁻¹ * (4 * ρ) = 4 := by field_simp
    rw [h4] at h3
    simpa using h3
  have h5 := hC h2 (by norm_num) hD (by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hρ).le, inv_mul_le_iff₀ hρ]
    linarith)
  rw [h1]
  refine h5.resize ?_ hC0 (by positivity) ?_ ?_
  · show ‖Real.smoothTransition _‖ ≤ 1
    rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · nlinarith [mul_nonneg hC0 hD]
  · nlinarith [mul_nonneg hC0 hD]

/-! ### 3. The letters -/

section

variable (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
  (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
  (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ)

/-- The claim of `see_atom_jet` for one letter. -/
def GasData.SeeAtomJet {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (k : ℕ) (P : ∀ (m : ℕ) [NeZero m], Atom m 𝒟.L → Prop) :
    Prop := ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
    ∀ Γ : Finset (Atom m 𝒟.L), 𝒟.Adm m Γ → outInv Γ = ∅ → ∀ (V : TorusConfig M m) (B : ℝ) (r : ℕ)
      (v : Fin r → TorusSite m → Fin M.dim → ℝ), 𝒟.SeeMoveOk m (𝒟.hull m Γ) V B v →
      ∀ (u : TorusConfig M (m * 𝒟.L)) (Z : GasData.Field M m 𝒟.L) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L),
      𝒟.SeeOnA m (𝒟.seeRd m Γ) V u → ∀ α ∈ Γ, 𝒟.maj m α ≠ 0 → P m α →
      SeeJet (fun θ : Fin r → ℝ => 𝒟.atomVal m (4 * 𝒟.t') (patOf Γ) (moveCfg M 𝒟.T v θ V) u tag
          (𝒟.seeFld m (patOf Γ) (𝒟.seeRd m Γ) (moveCfg M 𝒟.T v θ V) u Z) α)
        (𝒟.seeSize m α * Real.exp (2 * (𝒟.growth m α * 𝒟.fieldSq m α
          (𝒟.seeFld m (patOf Γ) (𝒟.seeRd m Γ) V u Z))))
        ((Real.exp 𝒟.p * B * (1 + 𝒟.loadOf m Γ)) ^ k *
          (1 + 𝒟.seeFldOn m (𝒟.hull m Γ) (𝒟.seeFld m (patOf Γ) (𝒟.seeRd m Γ) V u Z)))

/-- Growth factors are at least one. -/
lemma see_grow_nonneg {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (α : Atom m 𝒟.L)
    (Z : GasData.Field M m 𝒟.L) : 0 ≤ 𝒟.growth m α * 𝒟.fieldSq m α Z := by
  refine mul_nonneg ?_ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  cases α <;> simp only [GasData.growth, le_refl] <;>
    first | exact (Real.exp_pos _).le | positivity

lemma see_fldOn_nonneg {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (X : Finset (TorusSite m))
    (Z : GasData.Field M m 𝒟.L) : 0 ≤ 𝒟.seeFldOn m X Z :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

include hM hT hd0 hd0_lt hσ in
/-- **Letters with a profile.** -/
theorem see_att_jet : GasRegime M hM T ch K d0 σ fun 𝒟 => 𝒟.SeeAtomJet 2 fun m _ => 𝒟.SeeIsAtt m := by
  obtain ⟨C, hC, hcut⟩ := see_cut_jet M.dim
  refine (((see_exc_jet M hM T hT ch K).and (see_hard_bound M hM T hT ch K hd0 hd0_lt hσ)).and
    (((see_reg hT).and (see_mask_big M hM T hT ch K)).and ((hit_period M hM T ch K d0 σ).and
      (see_const (fun _ => C) fun _ _ _ _ _ _ _ => rfl)))).mono ?_
  rintro 𝒟 ⟨⟨h1, h2⟩, ⟨hreg, h3⟩, h4, h5⟩ m _ hm Γ hAdm hout V B r v hv u Z tag hon α hα hlive hatt
  obtain ⟨hl, -, hp1, hR1, hR3, ht0, ht'0, hpe, hRt⟩ := see_nums hreg
  obtain ⟨hb, -, -⟩ := see_sqrt_b hreg
  have hB1 := hv.one_le
  have hEB : 0 ≤ Real.exp 𝒟.p * B := by positivity
  set A := 𝒟.seeRd m Γ with hA
  set S := 𝒟.seeAtt m α with hS
  have hAh : ∀ x ∈ A, x ∉ 𝒟.hole m (patOf Γ) := fun x hx => (Finset.mem_filter.mp hx).2.1
  have hSA : ∀ x ∈ S, x ∈ 𝒟.hole m (patOf Γ) ∨ x ∈ A := fun x hx => by
    by_cases hxh : x ∈ 𝒟.hole m (patOf Γ)
    · exact Or.inl hxh
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxh, Or.inr ⟨α, hα, hx⟩⟩)
  have hexc := fun x (hx : x ∈ A) => h1 m hm (𝒟.hull m Γ) V B r v hv u x
    (GasData.see_rd_interior 𝒟 m hreg hm hx _ (by rw [torusSiteDist_self]; exact Nat.zero_le _))
    fun y hy => by rw [Finset.mem_singleton.mp hy]; exact hon x hx
  -- near the start the hard function does not move, the profile is a product of cutoffs
  have heq : (fun θ : Fin r → ℝ => 𝒟.atomVal m (4 * 𝒟.t') (patOf Γ) (moveCfg M 𝒟.T v θ V) u tag
      (𝒟.seeFld m (patOf Γ) A (moveCfg M 𝒟.T v θ V) u Z) α) =ᶠ[𝓝 0] fun θ =>
      (∏ x ∈ S \ 𝒟.hole m (patOf Γ), StepModel.angleCut (𝒟.R * 𝒟.t)
        (𝒟.chart.psi (𝒟.seeSpin m (moveCfg M 𝒟.T v θ V) u x))) * 𝒟.seeHard m (patOf Γ) u α := by
    filter_upwards [(Finset.eventually_all A).mpr fun x hx => (hexc x hx).1] with θ hθ
    rw [𝒟.see_att_eq m hatt]
    congr 1
    · unfold GasData.attach GasData.cutOn
      refine Finset.prod_congr rfl fun x hx => ?_
      obtain ⟨hxS, hxh⟩ := Finset.mem_sdiff.mp hx
      rw [see_ang_fld m hb ((hSA x hxS).resolve_left hxh) hxh]
    · exact see_hard_congr m hreg h3 (h4 m hm) (patOf Γ) fun x hx =>
        see_spins_fld m hb (hSA x hx) _ u Z fun hxA => hθ x hxA
  have hmv0 : moveCfg M 𝒟.T v 0 V = V := moveCfg_zero v V
  have hRt0 : 0 < 𝒟.R * 𝒟.t := by positivity
  have hmem : ∀ x ∈ S \ 𝒟.hole m (patOf Γ), x ∈ A := fun x hx =>
    (hSA x (Finset.mem_sdiff.mp hx).1).resolve_left (Finset.mem_sdiff.mp hx).2
  have jcut : ∀ x ∈ S \ 𝒟.hole m (patOf Γ), SeeJet (fun θ : Fin r → ℝ => StepModel.angleCut (𝒟.R * 𝒟.t)
      (𝒟.chart.psi (𝒟.seeSpin m (moveCfg M 𝒟.T v θ V) u x))) 1 (C * (Real.exp 𝒟.p * B)) := by
    intro x hx
    have h6 := (hexc x (hmem x hx)).2
    rw [mul_assoc 4] at h6
    refine hcut hRt0 h6 hEB ?_
    simp only [hmv0]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
    rw [Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h7 := Finset.single_le_sum (f := fun a => 𝒟.chart.psi (𝒟.seeSpin m V u x) a ^ 2)
      (fun a _ => sq_nonneg _) (Finset.mem_univ a)
    nlinarith [(hon x (hmem x hx)).2, sq_nonneg (𝒟.R * 𝒟.t)]
  have jprod := SeeJet.prod (S \ 𝒟.hole m (patOf Γ)) jcut (fun _ _ => zero_le_one) fun _ _ => by positivity
  rw [Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul] at jprod
  have hsz := h2 m hm α hatt (patOf Γ) u
  have hsz0 : 0 ≤ 𝒟.seeSize m α := (abs_nonneg _).trans hsz
  have jall := (jprod.mul (SeeJet.const (𝒟.seeHard m (patOf Γ) u α) le_rfl hsz) zero_le_one (by positivity)).congr heq
  rw [one_mul, add_zero] at jall
  refine jall.mono hsz0 ?_ (by positivity) ?_
  · exact le_mul_of_one_le_right hsz0 (Real.one_le_exp (mul_nonneg zero_le_two (see_grow_nonneg 𝒟 m α _)))
  -- the rate
  set s : ℝ := 1 + (𝒟.loadOf m Γ : ℝ) with hs
  have hs1 : 1 ≤ s := by have := Nat.cast_nonneg (α := ℝ) (𝒟.loadOf m Γ); linarith
  have hcard : ((S \ 𝒟.hole m (patOf Γ)).card : ℝ) ≤ (𝒟.R : ℝ) ^ 6 * s :=
    le_trans (by exact_mod_cast Finset.card_le_card fun x hx => hmem x hx) (GasData.see_rd_card 𝒟 m hreg hm Γ)
  have hRE : (𝒟.R : ℝ) ^ 6 * C ≤ Real.exp 𝒟.p := by
    calc (𝒟.R : ℝ) ^ 6 * C ≤ (𝒟.ell ^ 3) ^ 6 * 𝒟.ell :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) hR3 6) h5 (by linarith) (by positivity)
      _ = 𝒟.ell * 𝒟.ell ^ 18 := by ring
      _ ≤ 𝒟.p := see_ell_pow hreg (by norm_num)
      _ ≤ _ := by linarith
  have hf : 1 ≤ 1 + 𝒟.seeFldOn m (𝒟.hull m Γ) (𝒟.seeFld m (patOf Γ) A V u Z) := by
    linarith [see_fldOn_nonneg 𝒟 m (𝒟.hull m Γ) (𝒟.seeFld m (patOf Γ) A V u Z)]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hf)
  calc ((S \ 𝒟.hole m (patOf Γ)).card : ℝ) * (C * (Real.exp 𝒟.p * B))
      ≤ (𝒟.R : ℝ) ^ 6 * s * (C * (Real.exp 𝒟.p * B)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (𝒟.R : ℝ) ^ 6 * C * (Real.exp 𝒟.p * B * s) := by ring
    _ ≤ Real.exp 𝒟.p * (Real.exp 𝒟.p * B * s) := mul_le_mul_of_nonneg_right hRE (by positivity)
    _ ≤ Real.exp 𝒟.p * B * s * (Real.exp 𝒟.p * B * s) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [mul_assoc]
        exact le_mul_of_one_le_right (Real.exp_pos _).le (one_le_mul_of_one_le_of_one_le hB1 hs1)
    _ = _ := by ring

end

end PCMMassGap
