-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSums30B
import Mathlib

/-!
# Section 3, the gas of one step: norms of the polymers from the envelopes

`v1.tex` lines 1111-1130, `[SharpO4, (5.29)]`. The joint bounds of single families and the sums of the
envelopes at a site give the norms of `restW` and `seedW`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

/-- A factor is at most the product if all factors are at least one. -/
lemma gas_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, 1 ≤ f i) {a : ι} (ha : a ∈ s) :
    f a ≤ ∏ i ∈ s, f i := by
  rw [← Finset.mul_prod_erase s f ha]
  have h1 : 1 ≤ ∏ i ∈ s.erase a, f i := Finset.one_le_prod₀ fun i hi => h i (Finset.mem_of_mem_erase hi)
  have h2 := h a ha
  nlinarith

/-- Two different factors. -/
lemma gas_mul_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, 1 ≤ f i) {a b : ι}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) : f a * f b ≤ ∏ i ∈ s, f i := by
  rw [← Finset.mul_prod_erase s f ha]
  exact mul_le_mul_of_nonneg_left (gas_le_prod _ f (fun i hi => h i (Finset.mem_of_mem_erase hi))
    (Finset.mem_erase.2 ⟨hab.symm, hb⟩)) (by linarith [h a ha])

/-- Summing over fibers does not increase a sum of nonnegative terms. -/
lemma gas_fiber_sum {κ τ : Type*} [DecidableEq τ] (A : Finset κ) (π : κ → τ) (f : κ → ℝ) (hf : ∀ k ∈ A, 0 ≤ f k)
    (Λ : Finset τ) : ∑ l ∈ Λ, ∑ k ∈ A.filter (fun k => π k = l), f k ≤ ∑ k ∈ A, f k := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [Finset.sum_ite_eq]
  split_ifs
  · exact le_rfl
  · exact hf k hk

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ)

/-- The numbers of the class are nonnegative. -/
structure NormsNonneg : Prop where
  errB : ∀ l, 0 ≤ 𝒟.N.errB l
  errW : ∀ n o l, 0 ≤ 𝒟.N.errW n o l
  covB : ∀ l, 0 ≤ 𝒟.N.covB l
  covW : ∀ n l, 0 ≤ 𝒟.N.covW n l

variable {𝒟} {ε : ℝ} (m : ℕ) [NeZero m]

lemma card_supp_le (α : Atom m 𝒟.L) :
    ((𝒟.supp m α).card : ℝ) ≤ (((16 * 𝒟.R' + 1 : ℕ) : ℝ) ^ 2) * (𝒟.load m α : ℝ) := by
  have h : (𝒟.supp m α).card ≤ (16 * 𝒟.R' + 1) ^ 2 * 𝒟.load m α := by
    unfold load
    split_ifs with hc
    · exact hc
    · calc (𝒟.supp m α).card ≤ (𝒟.supp m α).card + 𝒟.baseLoad m α := Nat.le_add_right _ _
        _ = 1 * ((𝒟.supp m α).card + 𝒟.baseLoad m α) := (one_mul _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (Nat.succ_pos _))
  exact_mod_cast h

lemma maj_nonneg (hs : 𝒟.Scales ε) (hN : 𝒟.NormsNonneg) (α : Atom m 𝒟.L) : 0 ≤ 𝒟.maj m α := by
  have hH : 0 ≤ 𝒟.H := by linarith [hs.one_le_H]
  have hR : (0 : ℝ) ≤ 𝒟.R := Nat.cast_nonneg _
  have htiny : ∀ s, 0 ≤ 𝒟.tiny s := fun s => (Real.exp_pos _).le
  cases α <;> simp only [maj]
  case quad J => split_ifs; exacts [htiny _, le_rfl]
  case det J => split_ifs; exacts [htiny _, le_rfl]
  case oldB x X s =>
    exact mul_nonneg (mul_nonneg (pow_nonneg hR _) (pow_nonneg (by positivity) _)) (hN.errB _)
  case oldW x X =>
    exact mul_nonneg (pow_nonneg hR _) (tsum_nonneg fun s => mul_nonneg (by positivity) (hN.errW _ _ _))
  case covB x X D s g => exact hN.covB _
  case covW X D => exact tsum_nonneg fun s => hN.covW _ _
  all_goals first | exact (Real.exp_pos _).le | exact Real.rpow_nonneg hH _ | exact htiny _

lemma one_le_gain (hs : 𝒟.Scales ε) (α : Atom m 𝒟.L) : 1 ≤ 𝒟.gain m α := by
  have h : ∀ x : ℝ, 0 ≤ x → 1 ≤ 𝒟.H ^ x := fun x hx => Real.one_le_rpow hs.one_le_H hx
  cases α <;> simp only [gain] <;>
    first | exact h _ (by norm_num) | exact le_rfl | exact Real.one_le_exp hs.p_nonneg

/-- An atom is smooth, an old error, a covering label, or it has a gain of at least `H^{21/10}`. -/
lemma gain_cases (hs : 𝒟.Scales ε) (α : Atom m 𝒟.L) :
    α.IsVac ∨ α.IsOld ∨ α.IsCov ∨ 𝒟.H ^ (21 / 10 : ℝ) ≤ 𝒟.gain m α := by
  have h : ∀ x : ℝ, 21 / 10 ≤ x → 𝒟.H ^ (21 / 10 : ℝ) ≤ 𝒟.H ^ x := fun x hx =>
    Real.rpow_le_rpow_of_exponent_le hs.one_le_H hx
  cases α <;> simp only [Atom.IsVac, Atom.IsOld, Atom.IsCov, gain, true_or, or_true, false_or] <;>
    first | exact h _ (by norm_num) | exact hs.seed_gain

lemma gain_soft (hs : 𝒟.Scales ε) {α : Atom m 𝒟.L} (hα : α.IsVac ∨ α.IsOld) :
    𝒟.H ^ (1 / 5 : ℝ) ≤ 𝒟.gain m α := by
  have h : ∀ x : ℝ, 1 / 5 ≤ x → 𝒟.H ^ (1 / 5 : ℝ) ≤ 𝒟.H ^ x := fun x hx =>
    Real.rpow_le_rpow_of_exponent_le hs.one_le_H hx
  cases α <;> simp only [Atom.IsVac, Atom.IsOld, or_self] at hα <;> simp only [gain] <;>
    exact h _ (by norm_num)

lemma gain_old {α : Atom m 𝒟.L} (hα : α.IsOld) : 𝒟.gain m α = 𝒟.H ^ (19 / 10 : ℝ) := by
  cases α <;> simp only [Atom.IsOld] at hα <;> rfl

/-- A covering label comes with an input seed. -/
lemma seed_of_cov {Γ : Finset (Atom m 𝒟.L)} (hΓ : 𝒟.Adm m Γ) {α : Atom m 𝒟.L} (hα : α ∈ Γ)
    (hc : α.IsCov) : ∃ s, Atom.seed s ∈ Γ := by
  obtain ⟨e, he⟩ := (hΓ.2.1 α hα hc).2
  have h := hΓ.2.2.2 e (Finset.mem_biUnion.2 ⟨α, hα, he⟩)
  exact ⟨_, (Finset.mem_filter.1 h).2⟩

/-- The gain of a family that is neither smooth nor a single old error. -/
lemma gain_rest (hs : 𝒟.Scales ε) {Γ : Finset (Atom m 𝒟.L)} (hΓ : 𝒟.Adm m Γ) (hr : 𝒟.IsRest m Γ) :
    𝒟.H ^ (21 / 10 : ℝ) ≤ ∏ α ∈ Γ, 𝒟.gain m α := by
  have h1 : ∀ α ∈ Γ, 1 ≤ 𝒟.gain m α := fun α _ => one_le_gain m hs α
  by_cases hbig : ∃ α ∈ Γ, 𝒟.H ^ (21 / 10 : ℝ) ≤ 𝒟.gain m α
  · obtain ⟨α, hα, hg⟩ := hbig
    exact hg.trans (gas_le_prod Γ _ h1 hα)
  · push Not at hbig
    have hsoft : ∀ α ∈ Γ, α.IsVac ∨ α.IsOld := by
      intro α hα
      rcases gain_cases m hs α with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · obtain ⟨s, hsΓ⟩ := seed_of_cov m hΓ hα h
        exact absurd hs.seed_gain (not_le.2 (hbig _ hsΓ))
      · exact absurd h (not_le.2 (hbig α hα))
    obtain ⟨-, ⟨α, hα, hnv⟩, hsingle⟩ := hr
    have hold : α.IsOld := (hsoft α hα).resolve_left hnv
    have hne : ∃ β ∈ Γ, β ≠ α := by
      by_contra hno
      push Not at hno
      exact hsingle ⟨α, hold, Finset.eq_singleton_iff_unique_mem.2 ⟨hα, hno⟩⟩
    obtain ⟨β, hβ, hβα⟩ := hne
    have hH : 0 < 𝒟.H := by linarith [hs.one_le_H]
    calc 𝒟.H ^ (21 / 10 : ℝ) = 𝒟.H ^ (19 / 10 : ℝ) * 𝒟.H ^ (1 / 5 : ℝ) := by
          rw [← Real.rpow_add hH]; norm_num
      _ ≤ 𝒟.gain m α * 𝒟.gain m β := by
          rw [gain_old m hold]
          exact mul_le_mul_of_nonneg_left (gain_soft m hs (hsoft β hβ)) (Real.rpow_nonneg hH.le _)
      _ ≤ _ := gas_mul_le_prod Γ _ h1 hα hβ hβα.symm

/-- The gain of a family with a bad output bond. -/
lemma gain_seed (hs : 𝒟.Scales ε) {Γ : Finset (Atom m 𝒟.L)} (h : (outInv Γ).Nonempty) :
    Real.exp 𝒟.p ≤ ∏ α ∈ Γ, 𝒟.gain m α ∧ patOf Γ ≠ ∅ := by
  obtain ⟨e, he⟩ := h
  obtain ⟨α, hα, heα⟩ := Finset.mem_biUnion.1 he
  obtain ⟨s, rfl⟩ : ∃ s, α = .seed s := by
    cases α with
    | seed s => exact ⟨s, rfl⟩
    | _ => simp [Atom.inv] at heα
  refine ⟨gas_le_prod Γ (𝒟.gain m) (fun α _ => one_le_gain m hs α) hα, ?_⟩
  exact Finset.ne_empty_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ s, hα⟩)

lemma famBound_nonneg (hs : 𝒟.Scales ε) (hN : 𝒟.NormsNonneg) (Γ : Finset (Atom m 𝒟.L)) :
    0 ≤ 𝒟.famBound m Γ :=
  mul_nonneg (by positivity) (Finset.prod_nonneg fun α _ => maj_nonneg m hs hN α)

/-- The summable weight of an atom. -/
noncomputable def wgt (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (α : Atom m 𝒟.L) : ℝ :=
  𝒟.gain m α * 𝒟.maj m α * Real.exp ((gasExponent + 1) * (𝒟.load m α : ℝ))

lemma famBound_exp_le (hs : 𝒟.Scales ε) (hN : 𝒟.NormsNonneg) (Γ : Finset (Atom m 𝒟.L)) {g : ℝ}
    (hg : 0 < g) (hgain : g ≤ ∏ α ∈ Γ, 𝒟.gain m α) :
    Real.exp (gasExponent * (𝒟.loadOf m Γ : ℝ)) * 𝒟.famBound m Γ ≤
      𝒟.loss * g⁻¹ * ∏ α ∈ Γ, 𝒟.wgt m α := by
  set l : ℝ := (𝒟.loadOf m Γ : ℝ) with hl
  have hl0 : 0 ≤ l := Nat.cast_nonneg _
  have hmaj : 0 ≤ ∏ α ∈ Γ, 𝒟.maj m α := Finset.prod_nonneg fun α _ => maj_nonneg m hs hN α
  have hR : (0 : ℝ) ≤ (𝒟.R : ℝ) ^ 𝒟.D := by positivity
  have h1 : (1 + l) ^ 𝒟.D ≤ 3 * (𝒟.D.factorial : ℝ) * Real.exp l := by
    have h2 := Real.pow_div_factorial_le_exp (1 + l) (by linarith) 𝒟.D
    rw [div_le_iff₀ (by positivity), Real.exp_add] at h2
    have h3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    calc (1 + l) ^ 𝒟.D ≤ Real.exp 1 * Real.exp l * (𝒟.D.factorial : ℝ) := h2
      _ ≤ 3 * Real.exp l * (𝒟.D.factorial : ℝ) := by gcongr
      _ = _ := by ring
  have h4 : ∏ α ∈ Γ, 𝒟.wgt m α =
      (∏ α ∈ Γ, 𝒟.gain m α) * (∏ α ∈ Γ, 𝒟.maj m α) * Real.exp ((gasExponent + 1) * l) := by
    unfold wgt
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, hl, loadOf]
    push_cast; rfl
  have h5 : 1 ≤ g⁻¹ * ∏ α ∈ Γ, 𝒟.gain m α := by
    rw [inv_mul_eq_div, one_le_div hg]; exact hgain
  calc Real.exp (gasExponent * l) * 𝒟.famBound m Γ
      = (𝒟.R : ℝ) ^ 𝒟.D * (1 + l) ^ 𝒟.D * Real.exp (gasExponent * l) * ∏ α ∈ Γ, 𝒟.maj m α := by
        unfold famBound; rw [← hl]; ring
    _ ≤ (𝒟.R : ℝ) ^ 𝒟.D * (3 * (𝒟.D.factorial : ℝ) * Real.exp l) * Real.exp (gasExponent * l) *
          ∏ α ∈ Γ, 𝒟.maj m α := by gcongr
    _ = 𝒟.loss * Real.exp ((gasExponent + 1) * l) * (∏ α ∈ Γ, 𝒟.maj m α) * 1 := by
        unfold loss; rw [add_mul, one_mul, Real.exp_add]; ring
    _ ≤ 𝒟.loss * Real.exp ((gasExponent + 1) * l) * (∏ α ∈ Γ, 𝒟.maj m α) *
          (g⁻¹ * ∏ α ∈ Γ, 𝒟.gain m α) := by
        refine mul_le_mul_of_nonneg_left h5 (mul_nonneg (mul_nonneg ?_ (Real.exp_pos _).le) hmaj)
        unfold loss; positivity
    _ = _ := by rw [h4]; ring

/-- Sums of the envelopes at a support hit, the conclusion of `atom_hits`. -/
def Hits (𝒟 : GasData M σ) (m : ℕ) [NeZero m] : Prop := ∀ Y : TorusSite m,
  ∑ α ∈ Finset.univ.filter (fun α : Atom m 𝒟.L => Y ∈ 𝒟.supp m α),
    𝒟.gain m α * 𝒟.maj m α * Real.exp ((gasExponent + 2) * (𝒟.load m α : ℝ)) ≤
      (((16 * 𝒟.R' + 1 : ℕ) : ℝ) ^ 2)⁻¹

/-- Sum of the bounds of all connected families that hit a site and have gain at least `g`. -/
lemma sum_famBound_le (hs : 𝒟.Scales ε) (hN : 𝒟.NormsNonneg) (hh : 𝒟.Hits m) {g : ℝ} (hg : 0 < g)
    (O : TorusSite m) (A : Finset (Finset (Atom m 𝒟.L)))
    (hA : ∀ Γ ∈ A, IsSuppConnected (𝒟.supp m) Γ ∧ O ∈ 𝒟.hull m Γ ∧ g ≤ ∏ α ∈ Γ, 𝒟.gain m α) :
    ∑ Γ ∈ A, Real.exp (gasExponent * (𝒟.loadOf m Γ : ℝ)) * 𝒟.famBound m Γ ≤ 𝒟.loss * g⁻¹ := by
  have hK : (1 : ℝ) ≤ ((16 * 𝒟.R' + 1 : ℕ) : ℝ) ^ 2 := by
    refine one_le_pow₀ ?_
    exact_mod_cast Nat.succ_pos _
  have hw : ∀ α, 0 ≤ 𝒟.wgt m α := fun α => mul_nonneg (mul_nonneg
    (by linarith [one_le_gain m hs α]) (maj_nonneg m hs hN α)) (Real.exp_pos _).le
  have hloss : 0 ≤ 𝒟.loss * g⁻¹ := by unfold loss; positivity
  have h1 := gas_conn_sum (𝒟.supp m) (fun α => (𝒟.load m α : ℝ)) (𝒟.wgt m) (lt_of_lt_of_le one_pos hK)
    (fun α => Nat.cast_nonneg _) hw (card_supp_le m) (fun Y => by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun α _ => ?_)) (hh Y)
      unfold wgt
      rw [mul_assoc _ (Real.exp _), ← Real.exp_add]
      ring_nf) O
  calc ∑ Γ ∈ A, Real.exp (gasExponent * (𝒟.loadOf m Γ : ℝ)) * 𝒟.famBound m Γ
      ≤ ∑ Γ ∈ A, 𝒟.loss * g⁻¹ * ∏ α ∈ Γ, 𝒟.wgt m α :=
        Finset.sum_le_sum fun Γ hΓ => famBound_exp_le m hs hN Γ hg (hA Γ hΓ).2.2
    _ = 𝒟.loss * g⁻¹ * ∑ Γ ∈ A, ∏ α ∈ Γ, 𝒟.wgt m α := (Finset.mul_sum _ _ _).symm
    _ ≤ 𝒟.loss * g⁻¹ * 1 := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (h1.trans (inv_le_one_of_one_le₀ hK))) hloss
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun Γ hΓ => ?_) fun Γ _ _ =>
          Finset.prod_nonneg fun α _ => hw α
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hA Γ hΓ).1, (hA Γ hΓ).2.1⟩
    _ = _ := mul_one _

lemma mem_famsOf {X : Finset (TorusSite m)} {s : ℕ} {Γ : Finset (Atom m 𝒟.L)} :
    Γ ∈ 𝒟.famsOf m X s ↔ Γ.Nonempty ∧ IsSuppConnected (𝒟.supp m) Γ ∧ 𝒟.Adm m Γ ∧
      𝒟.hull m Γ = X ∧ 𝒟.loadOf m Γ = s := by
  unfold famsOf; rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ _)

/-- The joint bound of families without bad output bonds, from `smooth_family_bound` and
`seeded_family_bound`. -/
def RegBound (𝒟 : GasData M σ) (m : ℕ) [NeZero m] : Prop :=
  ∀ Γ : Finset (Atom m 𝒟.L), 𝒟.Adm m Γ → IsSuppConnected (𝒟.supp m) Γ → outInv Γ = ∅ →
    ∀ O ∈ 𝒟.hull m Γ, C8Bound M 𝒟.T (fun x => (torusSiteDist m O x : ℝ)) 𝒟.t'
      {V | SmallOnTorus M m (4 * 𝒟.t') (𝒟.hull m Γ) V} (𝒟.phi m (4 * 𝒟.t') Γ) (𝒟.famBound m Γ)

/-- The sup bound of families with bad output bonds. -/
def SupBound (𝒟 : GasData M σ) (m : ℕ) [NeZero m] : Prop :=
  ∀ Γ : Finset (Atom m 𝒟.L), 𝒟.Adm m Γ → IsSuppConnected (𝒟.supp m) Γ → patOf Γ ≠ ∅ →
    ∀ V : TorusConfig M m,
      (badBonds M m 𝒟.t' V).filter (fun e => bondEnd1 e ∈ 𝒟.hull m Γ ∧ bondEnd2 e ∈ 𝒟.hull m Γ) =
        outInv Γ → |𝒟.phi m 𝒟.t' Γ V| ≤ 𝒟.famBound m Γ

/-- Connected families at a site that belong to the remainder. -/
noncomputable def restAt (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (O : TorusSite m) :
    Finset (Finset (Atom m 𝒟.L)) := Finset.univ.filter fun Γ => (Γ.Nonempty ∧
      IsSuppConnected (𝒟.supp m) Γ ∧ 𝒟.Adm m Γ) ∧ O ∈ 𝒟.hull m Γ ∧ 𝒟.IsRest m Γ

/-- Connected families at a site that supply a bad output bond. -/
noncomputable def seedAt (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (O : TorusSite m) :
    Finset (Finset (Atom m 𝒟.L)) := Finset.univ.filter fun Γ => (Γ.Nonempty ∧
      IsSuppConnected (𝒟.supp m) Γ ∧ 𝒟.Adm m Γ) ∧ O ∈ 𝒟.hull m Γ ∧ (outInv Γ).Nonempty

lemma mem_restAt {O : TorusSite m} {Γ : Finset (Atom m 𝒟.L)} : Γ ∈ 𝒟.restAt m O ↔
    (Γ.Nonempty ∧ IsSuppConnected (𝒟.supp m) Γ ∧ 𝒟.Adm m Γ) ∧ O ∈ 𝒟.hull m Γ ∧ 𝒟.IsRest m Γ := by
  unfold restAt; rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ _)

lemma mem_seedAt {O : TorusSite m} {Γ : Finset (Atom m 𝒟.L)} : Γ ∈ 𝒟.seedAt m O ↔
    (Γ.Nonempty ∧ IsSuppConnected (𝒟.supp m) Γ ∧ 𝒟.Adm m Γ) ∧ O ∈ 𝒟.hull m Γ ∧ (outInv Γ).Nonempty := by
  unfold seedAt; rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ _)

lemma restAt_fiber {O : TorusSite m} {X : Finset (TorusSite m)} {s : ℕ} (hO : O ∈ X) :
    (𝒟.famsOf m X s).filter (𝒟.IsRest m) =
      (𝒟.restAt m O).filter (fun Γ => (𝒟.hull m Γ, 𝒟.loadOf m Γ) = (X, s)) := by
  ext Γ
  rw [Finset.mem_filter, Finset.mem_filter, mem_famsOf, mem_restAt, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩
    exact ⟨⟨⟨h1, h2, h3⟩, h4 ▸ hO, h6⟩, h4, h5⟩
  · rintro ⟨⟨⟨h1, h2, h3⟩, -, h6⟩, h4, h5⟩
    exact ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩

lemma seedAt_fiber {O : TorusSite m} {X : Finset (TorusSite m)} {D : Finset (TorusBond m)} {s : ℕ}
    (hO : O ∈ X) (hD : D.Nonempty) : (𝒟.famsOf m X s).filter (fun Γ => outInv Γ = D) =
      (𝒟.seedAt m O).filter (fun Γ => ((𝒟.hull m Γ, outInv Γ), 𝒟.loadOf m Γ) = ((X, D), s)) := by
  ext Γ
  rw [Finset.mem_filter, Finset.mem_filter, mem_famsOf, mem_seedAt, Prod.mk.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩
    exact ⟨⟨⟨h1, h2, h3⟩, h4 ▸ hO, h6 ▸ hD⟩, ⟨h4, h6⟩, h5⟩
  · rintro ⟨⟨⟨h1, h2, h3⟩, -, -⟩, ⟨h4, h6⟩, h5⟩
    exact ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩

/-- **The norm of the remainder.** -/
theorem restW_bound (hs : 𝒟.Scales ε) (hN : 𝒟.NormsNonneg)
    (hh : ∀ (m : ℕ) [NeZero m], 𝒟.Period m → 𝒟.Hits m)
    (hreg : ∀ (m : ℕ) [NeZero m], 𝒟.Period m → 𝒟.RegBound m) :
    𝒟.restW.Bound 𝒟.T 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H' gasExponent (ε * errCap 𝒟.H') := by
  intro m _ hm O
  have hfb := famBound_nonneg (𝒟 := 𝒟) m hs hN
  refine ⟨fun l => if O ∈ l.1 then ∑ Γ ∈ (𝒟.famsOf m l.1 l.2).filter (𝒟.IsRest m), 𝒟.famBound m Γ else 0,
    fun l => ?_, fun X s => ?_, fun Λ => ?_⟩
  · dsimp only
    split_ifs
    · exact Finset.sum_nonneg fun Γ _ => hfb Γ
    · exact le_rfl
  · by_cases hO : O ∈ X
    · have hcard : (1 : ℝ) ≤ X.card := by exact_mod_cast Finset.card_pos.2 ⟨O, hO⟩
      have h1 : C8Bound M 𝒟.T (fun x => (torusSiteDist m O x : ℝ)) 𝒟.t'
          {V | SmallOnTorus M m (4 * 𝒟.t') X V}
          (fun V => ∑ Γ ∈ (𝒟.famsOf m X s).filter (𝒟.IsRest m), 𝒟.phi m (4 * 𝒟.t') Γ V)
          (∑ Γ ∈ (𝒟.famsOf m X s).filter (𝒟.IsRest m), 𝒟.famBound m Γ) := by
        refine C8Bound.sum _ fun Γ hΓ => ?_
        obtain ⟨hf, hr⟩ := Finset.mem_filter.1 hΓ
        obtain ⟨-, hconn, hadm, rfl, -⟩ := (mem_famsOf m).1 hf
        exact hreg m hm Γ hadm hconn hr.1 O hO
      have h2 := C8Bound.const_mul h1 ((X.card : ℝ)⁻¹)
      dsimp only
      rw [ite_eq_left hO]
      intro r v hv q hq
      obtain ⟨h3, h4⟩ := h2 r v hv q hq
      have h5 : 𝒟.restW m O X s = fun V => (X.card : ℝ)⁻¹ *
          ∑ Γ ∈ (𝒟.famsOf m X s).filter (𝒟.IsRest m), 𝒟.phi m (4 * 𝒟.t') Γ V := by
        funext V
        unfold restW
        rw [ite_eq_left hO, div_eq_inv_mul]
      rw [h5]
      refine ⟨h3, fun hr => (h4 hr).trans ?_⟩
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (Finset.sum_nonneg fun Γ _ => hfb Γ) (inv_le_one_of_one_le₀ hcard)
    · dsimp only
      rw [ite_eq_right hO]
      have h5 : 𝒟.restW m O X s = fun _ => 0 := by funext V; unfold restW; rw [ite_eq_right hO]
      rw [h5]
      exact C8Bound.zero le_rfl
  · have hH : 0 < 𝒟.H := by linarith [hs.one_le_H]
    have hterm : ∀ l ∈ Λ, Real.exp (gasExponent * l.2) * (if O ∈ l.1 then
          ∑ Γ ∈ (𝒟.famsOf m l.1 l.2).filter (𝒟.IsRest m), 𝒟.famBound m Γ else 0) =
        ∑ Γ ∈ (𝒟.restAt m O).filter (fun Γ => (𝒟.hull m Γ, 𝒟.loadOf m Γ) = l),
          Real.exp (gasExponent * (𝒟.loadOf m Γ : ℝ)) * 𝒟.famBound m Γ := by
      rintro ⟨X, s⟩ -
      dsimp only
      by_cases hO : O ∈ X
      · rw [ite_eq_left hO, Finset.mul_sum, restAt_fiber m hO]
        refine Finset.sum_congr rfl fun Γ hΓ => ?_
        have h5 : 𝒟.loadOf m Γ = s := (Prod.mk.inj (Finset.mem_filter.1 hΓ).2).2
        rw [h5]
      · rw [ite_eq_right hO, mul_zero]
        symm
        refine Finset.sum_eq_zero fun Γ hΓ => absurd ?_ hO
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hΓ
        rw [← (Prod.mk.inj h2).1]
        exact ((mem_restAt m).1 h1).2.1
    calc ∑ l ∈ Λ, Real.exp (gasExponent * l.2) * (if O ∈ l.1 then
          ∑ Γ ∈ (𝒟.famsOf m l.1 l.2).filter (𝒟.IsRest m), 𝒟.famBound m Γ else 0)
        = _ := Finset.sum_congr rfl hterm
      _ ≤ ∑ Γ ∈ 𝒟.restAt m O, Real.exp (gasExponent * (𝒟.loadOf m Γ : ℝ)) * 𝒟.famBound m Γ :=
          gas_fiber_sum (𝒟.restAt m O) (fun Γ => (𝒟.hull m Γ, 𝒟.loadOf m Γ))
            (fun Γ => Real.exp (gasExponent * (𝒟.loadOf m Γ : ℝ)) * 𝒟.famBound m Γ)
            (fun Γ _ => mul_nonneg (Real.exp_pos _).le (hfb Γ)) Λ
      _ ≤ 𝒟.loss * (𝒟.H ^ (21 / 10 : ℝ))⁻¹ := by
          refine sum_famBound_le m hs hN (hh m hm) (Real.rpow_pos_of_pos hH _) O _ fun Γ hΓ => ?_
          obtain ⟨⟨-, h2, h3⟩, h4, h5⟩ := (mem_restAt m).1 hΓ
          exact ⟨h2, h4, gain_rest m hs h3 h5⟩
      _ = 𝒟.loss * 𝒟.H ^ (-(21 / 10 : ℝ)) := by rw [Real.rpow_neg hH.le]
      _ ≤ _ := hs.rest

/-- **The norm of the polymers with bad output bonds.** -/
theorem seedW_bound (hs : 𝒟.Scales ε) (hN : 𝒟.NormsNonneg)
    (hh : ∀ (m : ℕ) [NeZero m], 𝒟.Period m → 𝒟.Hits m)
    (hsup : ∀ (m : ℕ) [NeZero m], 𝒟.Period m → 𝒟.SupBound m) :
    𝒟.seedW.Bound 𝒟.L 𝒟.Cadm 𝒟.H' gasExponent (seedCap 𝒟.P 𝒟.H') := by
  intro m _ hm
  have hfb := famBound_nonneg (𝒟 := 𝒟) m hs hN
  refine ⟨fun l => if l.1.2.Nonempty then
    ∑ Γ ∈ (𝒟.famsOf m l.1.1 l.2).filter (fun Γ => outInv Γ = l.1.2), 𝒟.famBound m Γ else 0,
    fun l => ?_, fun X D s V => ?_, fun O Λ => ?_⟩
  · dsimp only
    split_ifs
    · exact Finset.sum_nonneg fun Γ _ => hfb Γ
    · exact le_rfl
  · unfold seedW
    dsimp only
    split_ifs with h1 h2 h2
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun Γ hΓ => ?_)
      obtain ⟨hf, hD⟩ := Finset.mem_filter.1 hΓ
      obtain ⟨-, hconn, hadm, rfl, -⟩ := (mem_famsOf m).1 hf
      refine hsup m hm Γ hadm hconn (gain_seed m hs (hD ▸ h2)).2 V ?_
      rw [hD]; exact h1.2
    · exact absurd h1.1 h2
    · rw [abs_zero]; exact Finset.sum_nonneg fun Γ _ => hfb Γ
    · rw [abs_zero]
  · have hterm : ∀ l ∈ Λ.filter (fun l => O ∈ l.1.1), Real.exp (gasExponent * l.2) *
          (if l.1.2.Nonempty then
          ∑ Γ ∈ (𝒟.famsOf m l.1.1 l.2).filter (fun Γ => outInv Γ = l.1.2), 𝒟.famBound m Γ else 0) =
        ∑ Γ ∈ (𝒟.seedAt m O).filter (fun Γ => ((𝒟.hull m Γ, outInv Γ), 𝒟.loadOf m Γ) = l),
          Real.exp (gasExponent * (𝒟.loadOf m Γ : ℝ)) * 𝒟.famBound m Γ := by
      rintro ⟨⟨X, D⟩, s⟩ hl
      have hO : O ∈ X := (Finset.mem_filter.1 hl).2
      dsimp only
      by_cases hD : D.Nonempty
      · rw [ite_eq_left hD, Finset.mul_sum, seedAt_fiber m hO hD]
        refine Finset.sum_congr rfl fun Γ hΓ => ?_
        have h5 : 𝒟.loadOf m Γ = s := (Prod.mk.inj (Finset.mem_filter.1 hΓ).2).2
        rw [h5]
      · rw [ite_eq_right hD, mul_zero]
        symm
        refine Finset.sum_eq_zero fun Γ hΓ => absurd ?_ hD
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hΓ
        rw [← (Prod.mk.inj (Prod.mk.inj h2).1).2]
        exact ((mem_seedAt m).1 h1).2.2
    calc ∑ l ∈ Λ.filter (fun l => O ∈ l.1.1), Real.exp (gasExponent * l.2) * (if l.1.2.Nonempty then
          ∑ Γ ∈ (𝒟.famsOf m l.1.1 l.2).filter (fun Γ => outInv Γ = l.1.2), 𝒟.famBound m Γ else 0)
        = _ := Finset.sum_congr rfl hterm
      _ ≤ ∑ Γ ∈ 𝒟.seedAt m O, Real.exp (gasExponent * (𝒟.loadOf m Γ : ℝ)) * 𝒟.famBound m Γ :=
          gas_fiber_sum (𝒟.seedAt m O) (fun Γ => ((𝒟.hull m Γ, outInv Γ), 𝒟.loadOf m Γ))
            (fun Γ => Real.exp (gasExponent * (𝒟.loadOf m Γ : ℝ)) * 𝒟.famBound m Γ)
            (fun Γ _ => mul_nonneg (Real.exp_pos _).le (hfb Γ)) (Λ.filter (fun l => O ∈ l.1.1))
      _ ≤ 𝒟.loss * (Real.exp 𝒟.p)⁻¹ := by
          refine sum_famBound_le m hs hN (hh m hm) (Real.exp_pos _) O _ fun Γ hΓ => ?_
          obtain ⟨⟨-, h2, h3⟩, h4, h5⟩ := (mem_seedAt m).1 hΓ
          exact ⟨h2, h4, (gain_seed m hs h5).1⟩
      _ = 𝒟.loss * Real.exp (-𝒟.p) := by rw [Real.exp_neg]
      _ ≤ _ := hs.seed

end GasData

end PCMMassGap
