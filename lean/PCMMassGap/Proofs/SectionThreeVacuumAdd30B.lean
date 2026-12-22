-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumPair30B
import Mathlib

/-!
# Section 3, the vacuum part: sums of error families

The sum of two regular families is regular, the sum of two corrections is a correction, and the torus sums
add.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical MeasureTheory

variable {M : PCMGroupRep}

/-- Sum of two families. -/
noncomputable def ErrFamily.add (F G : ErrFamily M) : ErrFamily M where
  bulk X s q := F.bulk X s q + G.bulk X s q
  wind n o X s V := F.wind n o X s V + G.wind n o X s V

lemma ne_zero_or_of_fun_add {α : Type*} {f g : α → ℝ} (h : (fun x => f x + g x) ≠ 0) : f ≠ 0 ∨ g ≠ 0 := by
  by_contra h1
  push Not at h1
  exact h (by rw [h1.1, h1.2]; funext x; simp)

lemma vac_sum_exp_add {ι : Type*} (S : Finset ι) (e N N' : ι → ℝ) {c c' : ℝ} (h : ∑ l ∈ S, e l * N l ≤ c)
    (h' : ∑ l ∈ S, e l * N' l ≤ c') : ∑ l ∈ S, e l * (N l + N' l) ≤ c + c' := by
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_le_add h h'

variable {R : ℕ} {Per : ℕ → Prop} {A c c' : ℝ} {F G : ErrFamily M}

lemma ErrFamily.Str.add (h : F.Str R Per) (k : G.Str R Per) : (F.add G).Str R Per := by
  constructor
  · exact fun X s h1 => (ne_zero_or_of_fun_add h1).elim (h.bulk_shape X s) (k.bulk_shape X s)
  · intro X s q q' h1
    simp only [ErrFamily.add, h.bulk_local X s q q' h1, k.bulk_local X s q q' h1]
  · exact fun X s => (h.bulk_meas X s).add (k.bulk_meas X s)
  · intro X s u v q
    simp only [ErrFamily.add, h.bulk_spin, k.bulk_spin]
  · intro X s g q
    simp only [ErrFamily.add, h.bulk_square, k.bulk_square]
  · exact fun n _ hn o X s h1 => (ne_zero_or_of_fun_add h1).elim (h.wind_shape n hn o X s)
      (k.wind_shape n hn o X s)
  · intro n _ hn o X s V V' h1
    simp only [ErrFamily.add, h.wind_local n hn o X s V V' h1, k.wind_local n hn o X s V V' h1]
  · exact fun n _ hn o X s => (h.wind_meas n hn o X s).add (k.wind_meas n hn o X s)

lemma ErrFamily.Bdd.str (h : F.Bdd R Per A c) : F.Str R Per :=
  ⟨h.bulk_shape, h.bulk_local, h.bulk_meas, h.bulk_spin, h.bulk_square, h.wind_shape, h.wind_local,
    h.wind_meas⟩

theorem ErrFamily.Bdd.add (h : F.Bdd R Per A c) (k : G.Bdd R Per A c') : (F.add G).Bdd R Per A (c + c') := by
  have hs := h.str.add k.str
  refine ⟨hs.bulk_shape, hs.bulk_local, hs.bulk_meas, hs.bulk_spin, hs.bulk_square, ?_, hs.wind_shape,
    hs.wind_local, hs.wind_meas, fun n _ hn o => ?_⟩
  · obtain ⟨N, h1, h2, h3⟩ := h.bulk_bound
    obtain ⟨N', k1, k2, k3⟩ := k.bulk_bound
    exact ⟨fun l => N l + N' l, fun l => add_nonneg (h1 l) (k1 l),
      fun X s q => (abs_add_le _ _).trans (add_le_add (h2 X s q) (k2 X s q)),
      fun S => vac_sum_exp_add S _ N N' (h3 S) (k3 S)⟩
  · obtain ⟨N, h1, h2, h3⟩ := h.wind_bound n hn o
    obtain ⟨N', k1, k2, k3⟩ := k.wind_bound n hn o
    exact ⟨fun l => N l + N' l, fun l => add_nonneg (h1 l) (k1 l),
      fun X s q => (abs_add_le _ _).trans (add_le_add (h2 X s q) (k2 X s q)),
      fun S => vac_sum_exp_add S _ N N' (h3 S) (k3 S)⟩

section Level

variable {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} {Cadm P H : ℝ}

theorem ErrFamily.Reg.add (h : F.Reg T L Cadm P H A c) (k : G.Reg T L Cadm P H A c') :
    (F.add G).Reg T L Cadm P H A (c + c') := by
  have hs := h.str.add k.str
  refine ⟨hs.bulk_shape, hs.bulk_local, hs.bulk_meas, hs.bulk_spin, hs.bulk_square, ?_, hs.wind_shape,
    hs.wind_local, hs.wind_meas, fun n _ hn o => ?_⟩
  · obtain ⟨N, h1, h2, h3⟩ := h.bulk_bound
    obtain ⟨N', k1, k2, k3⟩ := k.bulk_bound
    exact ⟨fun l => N l + N' l, fun l => add_nonneg (h1 l) (k1 l), fun X s => (h2 X s).add (k2 X s),
      fun S => vac_sum_exp_add S _ N N' (h3 S) (k3 S)⟩
  · obtain ⟨N, h1, h2, h3⟩ := h.wind_bound n hn o
    obtain ⟨N', k1, k2, k3⟩ := k.wind_bound n hn o
    exact ⟨fun l => N l + N' l, fun l => add_nonneg (h1 l) (k1 l), fun X s => (h2 X s).add (k2 X s),
      fun S => vac_sum_exp_add S _ N N' (h3 S) (k3 S)⟩

lemma ErrFamily.Reg.mono (h : F.Reg T L Cadm P H A c) (hc : c ≤ c') : F.Reg T L Cadm P H A c' := by
  refine ⟨h.bulk_shape, h.bulk_local, h.bulk_meas, h.bulk_spin, h.bulk_square, ?_, h.wind_shape, h.wind_local,
    h.wind_meas, fun n _ hn o => ?_⟩
  · obtain ⟨N, h1, h2, h3⟩ := h.bulk_bound
    exact ⟨N, h1, h2, fun S => (h3 S).trans hc⟩
  · obtain ⟨N, h1, h2, h3⟩ := h.wind_bound n hn o
    exact ⟨N, h1, h2, fun S => (h3 S).trans hc⟩

theorem ErrFamily.IsCorrection.add (h : F.IsCorrection L Cadm P H A c) (k : G.IsCorrection L Cadm P H A c') :
    (F.add G).IsCorrection L Cadm P H A (c + c') := by
  have hs := h.bdd.add k.bdd
  refine ⟨hs.bulk_shape, hs.bulk_local, hs.bulk_meas, hs.bulk_spin, hs.bulk_square, fun X s q hg => ?_,
    hs.bulk_bound, hs.wind_shape, hs.wind_local, hs.wind_meas, fun n _ hn o X s V hg => ?_, hs.wind_bound⟩
  · simp only [ErrFamily.add, h.bulk_bad X s q hg, k.bulk_bad X s q hg, add_zero]
  · simp only [ErrFamily.add, h.wind_bad n hn o X s V hg, k.wind_bad n hn o X s V hg, add_zero]

lemma ErrFamily.IsCorrection.mono (h : F.IsCorrection L Cadm P H A c) (hc : c ≤ c') :
    F.IsCorrection L Cadm P H A c' := by
  refine ⟨h.bulk_shape, h.bulk_local, h.bulk_meas, h.bulk_spin, h.bulk_square, h.bulk_bad, ?_, h.wind_shape,
    h.wind_local, h.wind_meas, h.wind_bad, fun n _ hn o => ?_⟩
  · obtain ⟨N, h1, h2, h3⟩ := h.bulk_bound
    exact ⟨N, h1, h2, fun S => (h3 S).trans hc⟩
  · obtain ⟨N, h1, h2, h3⟩ := h.wind_bound n hn o
    exact ⟨N, h1, h2, fun S => (h3 S).trans hc⟩

/-- Negative of a family. -/
noncomputable def ErrFamily.neg (F : ErrFamily M) : ErrFamily M where
  bulk X s q := -F.bulk X s q
  wind n o X s V := -F.wind n o X s V

theorem ErrFamily.IsCorrection.neg (h : F.IsCorrection L Cadm P H A c) : F.neg.IsCorrection L Cadm P H A c := by
  have hz : ∀ {α : Type} {f : α → ℝ}, (fun x => -f x) ≠ 0 → f ≠ 0 := fun h1 h2 =>
    h1 (by rw [h2]; funext x; simp)
  refine ⟨fun X s h1 => h.bulk_shape X s (hz h1), ?_, fun X s => (h.bulk_meas X s).neg, ?_, ?_, ?_, ?_,
    fun n _ hn o X s h1 => h.wind_shape n hn o X s (hz h1), ?_, fun n _ hn o X s => (h.wind_meas n hn o X s).neg,
    ?_, fun n _ hn o => ?_⟩
  · intro X s q q' h1; simp only [ErrFamily.neg, h.bulk_local X s q q' h1]
  · intro X s u v q; simp only [ErrFamily.neg, h.bulk_spin]
  · intro X s g q; simp only [ErrFamily.neg, h.bulk_square]
  · intro X s q hg; simp only [ErrFamily.neg, h.bulk_bad X s q hg, neg_zero]
  · obtain ⟨N, h1, h2, h3⟩ := h.bulk_bound
    exact ⟨N, h1, fun X s q => by simp only [ErrFamily.neg, abs_neg]; exact h2 X s q, h3⟩
  · intro n _ hn o X s V V' h1; simp only [ErrFamily.neg, h.wind_local n hn o X s V V' h1]
  · intro n _ hn o X s V hg; simp only [ErrFamily.neg, h.wind_bad n hn o X s V hg, neg_zero]
  · obtain ⟨N, h1, h2, h3⟩ := h.wind_bound n hn o
    exact ⟨N, h1, fun X s q => by simp only [ErrFamily.neg, abs_neg]; exact h2 X s q, h3⟩

theorem ErrFamily.Reg.neg (h : F.Reg T L Cadm P H A c) : F.neg.Reg T L Cadm P H A c := by
  have hz : ∀ {α : Type} {f : α → ℝ}, (fun x => -f x) ≠ 0 → f ≠ 0 := fun h1 h2 =>
    h1 (by rw [h2]; funext x; simp)
  refine ⟨fun X s h1 => h.bulk_shape X s (hz h1), ?_, fun X s => (h.bulk_meas X s).neg, ?_, ?_, ?_,
    fun n _ hn o X s h1 => h.wind_shape n hn o X s (hz h1), ?_, fun n _ hn o X s => (h.wind_meas n hn o X s).neg,
    fun n _ hn o => ?_⟩
  · intro X s q q' h1; simp only [ErrFamily.neg, h.bulk_local X s q q' h1]
  · intro X s u v q; simp only [ErrFamily.neg, h.bulk_spin]
  · intro X s g q; simp only [ErrFamily.neg, h.bulk_square]
  · obtain ⟨N, h1, h2, h3⟩ := h.bulk_bound
    exact ⟨N, h1, fun X s => (h2 X s).neg, h3⟩
  · intro n _ hn o X s V V' h1; simp only [ErrFamily.neg, h.wind_local n hn o X s V V' h1]
  · obtain ⟨N, h1, h2, h3⟩ := h.wind_bound n hn o
    exact ⟨N, h1, fun X s => (h2 X s).neg, h3⟩

end Level

lemma ErrFamily.neg_bareSum (F : ErrFamily M) (R n : ℕ) [NeZero n] (V : TorusConfig M n) :
    F.neg.bareSum R n V = -F.bareSum R n V := by
  unfold ErrFamily.bareSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [neg_add, ← tsum_neg, ← tsum_neg]
  congr 1
  exact tsum_congr fun l => by simp only [ErrFamily.neg]; split_ifs <;> simp

lemma ErrFamily.neg_torusSum (F : ErrFamily M) (R n : ℕ) [NeZero n] (t : ℝ) (V : TorusConfig M n) :
    F.neg.torusSum R n t V = -F.torusSum R n t V := by
  unfold ErrFamily.torusSum ErrFamily.anchorSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [neg_add, ← tsum_neg, ← tsum_neg]
  congr 1
  · exact tsum_congr fun l => by simp only [ErrFamily.neg]; split_ifs <;> simp
  · exact tsum_congr fun l => by simp only [ErrFamily.neg]; split_ifs <;> simp

lemma ErrFamily.Bdd.summable_bulk (h : F.Bdd R Per A c) (hA : 0 ≤ A) (n : ℕ) (q : LatticeSite → M.G) :
    Summable fun l : Finset LatticeSite × ℕ => if IsShort n R l.2 then F.bulk l.1 l.2 q else 0 := by
  obtain ⟨N, h1, h2, h3⟩ := h.bulk_bound
  refine Summable.of_norm_bounded (g := N) ?_ fun l => ?_
  · refine summable_of_sum_le (c := c) h1 fun u => (Finset.sum_le_sum fun l _ => ?_).trans (h3 u)
    exact le_mul_of_one_le_left (h1 _) (Real.one_le_exp (by positivity))
  · split_ifs
    · exact h2 _ _ q
    · rw [norm_zero]; exact h1 l

/-- The sums without masks of two bounded families add. -/
theorem ErrFamily.Bdd.bareSum_add (h : F.Bdd R Per A c) (k : G.Bdd R Per A c') (hA : 0 ≤ A) {n : ℕ} [NeZero n]
    (hn : Per n) (V : TorusConfig M n) : (F.add G).bareSum R n V = F.bareSum R n V + G.bareSum R n V := by
  unfold ErrFamily.bareSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun o _ => ?_
  have h1 : ∀ l : Finset LatticeSite × ℕ, (if IsShort n R l.2 then (F.add G).bulk l.1 l.2 (anchoredCfg V o)
      else 0) = (if IsShort n R l.2 then F.bulk l.1 l.2 (anchoredCfg V o) else 0) +
        if IsShort n R l.2 then G.bulk l.1 l.2 (anchoredCfg V o) else 0 := fun l => by
    simp only [ErrFamily.add]; split_ifs <;> simp
  rw [tsum_congr h1, (h.summable_bulk hA n _).tsum_add (k.summable_bulk hA n _)]
  have h2 := (h.summable_wind hA hn o V).tsum_add (k.summable_wind hA hn o V)
  simp only [ErrFamily.add]
  rw [h2]; ring

lemma masked_add (t : ℝ) (F G : ErrFamily M) : (F.add G).masked t = (F.masked t).add (G.masked t) := by
  unfold ErrFamily.masked ErrFamily.add
  congr 1
  · funext X s q; dsimp only; split_ifs <;> simp
  · funext n o X s V; dsimp only; split_ifs <;> simp

/-- The masked sums of two regular families add. -/
theorem ErrFamily.Reg.torusSum_add {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ}
    {Cadm P H : ℝ} (h : F.Reg T L Cadm P H A c) (k : G.Reg T L Cadm P H A c') (hA : 0 ≤ A)
    (ht : 0 < terminalCutoff P H) {n : ℕ} [NeZero n] (hn : LevelPeriod M L Cadm H n) (V : TorusConfig M n) :
    (F.add G).torusSum (levelRad H) n (terminalCutoff P H) V =
      F.torusSum (levelRad H) n (terminalCutoff P H) V + G.torusSum (levelRad H) n (terminalCutoff P H) V := by
  rw [torusSum_eq_bareSum, torusSum_eq_bareSum, torusSum_eq_bareSum, masked_add]
  exact (masked_bdd h ht).bareSum_add (masked_bdd k ht) hA hn V

/-! ### Families with one label -/

/-- The family with one bulk label `(B, s)`. -/
noncomputable def ErrFamily.single (B : Finset LatticeSite) (s : ℕ) (f : (LatticeSite → M.G) → ℝ) :
    ErrFamily M where
  bulk X s' q := if X = B ∧ s' = s then f q else 0
  wind _ _ _ _ _ := 0

section Single

variable {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} {Cadm P H : ℝ}
  {B : Finset LatticeSite} {s : ℕ} {f : (LatticeSite → M.G) → ℝ}

lemma image_eq_iff_of_inv (hB : ∀ g : Fin 8, B.image (squareSym g) = B) (X : Finset LatticeSite) (g : Fin 8) :
    X.image (squareSym g) = B ↔ X = B := by
  constructor
  · intro h
    exact Finset.image_injective (squareSym_injective g) (h.trans (hB g).symm)
  · rintro rfl; exact hB g

theorem single_str (R : ℕ) (Per : ℕ → Prop) (hshape : BulkShape R B s) (hloc : DependsOnSites B f)
    (hmeas : Measurable f) (hspin : ∀ (u v : M.G) q, f (fun x => u * q x * v) = f q)
    (hsq : ∀ (g : Fin 8) q, f (fun x => q (squareSym g x)) = f q)
    (hB : ∀ g : Fin 8, B.image (squareSym g) = B) : (ErrFamily.single B s f).Str R Per := by
  constructor
  · intro X s' h1
    by_cases h : X = B ∧ s' = s
    · rw [h.1, h.2]; exact hshape
    · exact absurd (funext fun q => ite_eq_right h) h1
  · intro X s' q q' h1
    simp only [ErrFamily.single]
    split_ifs with h
    · exact hloc q q' (h.1 ▸ h1)
    · rfl
  · intro X s'
    simp only [ErrFamily.single]
    split_ifs
    · exact hmeas
    · exact measurable_const
  · intro X s' u v q
    simp only [ErrFamily.single, hspin]
  · intro X s' g q
    simp only [ErrFamily.single, image_eq_iff_of_inv hB, hsq]
  · exact fun n _ _ o X s' h => absurd rfl h
  · exact fun n _ _ o X s' V V' _ => rfl
  · exact fun n _ _ o X s' => measurable_const

lemma sum_single_le {A K : ℝ} (hK : 0 ≤ K) (S : Finset (Finset LatticeSite × ℕ)) :
    ∑ l ∈ S, Real.exp (A * l.2) * (if l = (B, s) then K else 0) ≤ Real.exp (A * s) * K := by
  have h1 : ∀ l ∈ S, Real.exp (A * l.2) * (if l = (B, s) then K else 0) =
      if l = (B, s) then Real.exp (A * s) * K else 0 := fun l _ => by
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (Real.exp_pos _).le hK

theorem single_reg {A K : ℝ} (hK : 0 ≤ K) (h : (ErrFamily.single B s f).Str (levelRad H) (LevelPeriod M L Cadm H))
    (hf : C8Bound M T latNorm (terminalCutoff P H) {q | SmallOn M (4 * terminalCutoff P H) B q} f K) :
    (ErrFamily.single B s f).Reg T L Cadm P H A (Real.exp (A * s) * K) := by
  refine ⟨h.bulk_shape, h.bulk_local, h.bulk_meas, h.bulk_spin, h.bulk_square, ?_, h.wind_shape,
    h.wind_local, h.wind_meas, fun n _ hn o => ?_⟩
  · refine ⟨fun l => if l = (B, s) then K else 0, fun l => ?_, fun X s' => ?_, sum_single_le hK⟩
    · dsimp only; split_ifs
      · exact hK
      · exact le_rfl
    · by_cases h1 : X = B ∧ s' = s
      · obtain ⟨rfl, rfl⟩ := h1
        simp only [ErrFamily.single, and_self, ite_true]
        exact hf
      · have h2 : ¬((X, s') = (B, s)) := fun h3 => h1 ⟨(Prod.mk.inj h3).1, (Prod.mk.inj h3).2⟩
        simp only [ErrFamily.single, h1, h2, ite_false]
        exact C8Bound.zero le_rfl
  · refine ⟨fun _ => 0, fun _ => le_rfl, fun X s' => C8Bound.zero le_rfl, fun S => ?_⟩
    simp only [mul_zero, Finset.sum_const_zero]
    exact mul_nonneg (Real.exp_pos _).le hK

theorem single_isCorrection {A K : ℝ} (hK : 0 ≤ K)
    (h : (ErrFamily.single B s f).Str (levelRad H) (LevelPeriod M L Cadm H)) (hf : ∀ q, |f q| ≤ K)
    (hbad : ∀ q, GoodOn M (terminalCutoff P H) B q → f q = 0) :
    (ErrFamily.single B s f).IsCorrection L Cadm P H A (Real.exp (A * s) * K) := by
  refine ⟨h.bulk_shape, h.bulk_local, h.bulk_meas, h.bulk_spin, h.bulk_square, fun X s' q hg => ?_, ?_,
    h.wind_shape, h.wind_local, h.wind_meas, fun n _ hn o X s' V hg => rfl, fun n _ hn o => ?_⟩
  · simp only [ErrFamily.single]
    split_ifs with h1
    · exact hbad q (h1.1 ▸ hg)
    · rfl
  · refine ⟨fun l => if l = (B, s) then K else 0, fun l => ?_, fun X s' q => ?_, sum_single_le hK⟩
    · dsimp only; split_ifs
      · exact hK
      · exact le_rfl
    · by_cases h1 : X = B ∧ s' = s
      · obtain ⟨rfl, rfl⟩ := h1
        simp only [ErrFamily.single, and_self, ite_true]
        exact hf q
      · have h2 : ¬((X, s') = (B, s)) := fun h3 => h1 ⟨(Prod.mk.inj h3).1, (Prod.mk.inj h3).2⟩
        simp only [ErrFamily.single, h1, h2, ite_false, abs_zero]; exact le_rfl
  · refine ⟨fun _ => 0, fun _ => le_rfl, fun X s' V => by simp [ErrFamily.single], fun S => ?_⟩
    simp only [mul_zero, Finset.sum_const_zero]
    exact mul_nonneg (Real.exp_pos _).le hK

/-- Torus sum of a family with one short label. -/
lemma single_bareSum {R n : ℕ} [NeZero n] (hs : IsShort n R s) (V : TorusConfig M n) :
    (ErrFamily.single B s f).bareSum R n V = ∑ o : TorusSite n, f (anchoredCfg V o) := by
  unfold ErrFamily.bareSum
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [tsum_eq_single (B, s) fun l hl => ?_]
  · simp [ErrFamily.single, hs]
  · have h1 : ¬(l.1 = B ∧ l.2 = s) := fun h => hl (Prod.ext h.1 h.2)
    simp [ErrFamily.single, h1]

lemma single_torusSum {R n : ℕ} [NeZero n] (hs : IsShort n R s) (t : ℝ) (V : TorusConfig M n) :
    (ErrFamily.single B s f).torusSum R n t V =
      ∑ o : TorusSite n, if GoodOn M t B (anchoredCfg V o) then f (anchoredCfg V o) else 0 := by
  unfold ErrFamily.torusSum ErrFamily.anchorSum
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [tsum_eq_single (B, s) fun l hl => ?_]
  · simp [ErrFamily.single, hs]
  · have h1 : ¬(l.1 = B ∧ l.2 = s) := fun h => hl (Prod.ext h.1 h.2)
    simp [ErrFamily.single, h1]

end Single

end PCMMassGap
