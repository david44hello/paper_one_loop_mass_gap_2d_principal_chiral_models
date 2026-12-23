-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeExtractFam30B
import Mathlib

/-!
# Section 3, extraction: the sum of local terms is a regular family plus corrections

* `Terms.err_reg`, `Terms.err_square`, `Terms.err_normalized`: the smooth values give a regular family.
* `Terms.corr_isCorrection`: the differences give a family of corrections.
* `Terms.sum_split`: the identity on every torus.
* `Terms.add`: two collections of terms give one, with the sum of the norms.
-/

@[expose] public section

namespace PCMMassGap

namespace Extract

open scoped BigOperators Matrix
open MeasureTheory Classical

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-! ### 1. The masks -/

lemma goodOn_iff {t : ℝ} {X : Finset LatticeSite} {q : LatticeSite → M.G} :
    GoodOn M t X q ↔ ∀ u ∈ X, ∀ v ∈ X, |u.1 - v.1| + |u.2 - v.2| = 1 → M.chordDist (q u) (q v) ≤ t := by
  constructor
  · intro h u hu v hv huv
    obtain ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := exists_bond_of_step huv
    · have h3 := h e (h1 ▸ hu) (h2 ▸ hv)
      unfold latBondChord at h3
      rwa [h1, h2] at h3
    · have h3 := h e (h1 ▸ hv) (h2 ▸ hu)
      unfold latBondChord at h3
      rwa [h1, h2, chordDist_symm_def] at h3
  · intro h e h1 h2
    refine h _ h1 _ h2 ?_
    rcases e with ⟨x, b⟩
    cases b <;> simp [latBondTip]

lemma goodOn_sym {t : ℝ} {X : Finset LatticeSite} (g : Fin 8) (hX : X.image (squareSym g) = X)
    (q : LatticeSite → M.G) : GoodOn M t X (fun x => q (squareSym g x)) ↔ GoodOn M t X q := by
  rw [goodOn_iff, goodOn_iff]
  constructor
  · intro h u hu v hv huv
    rw [← hX] at hu hv
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
    exact h u' hu' v' hv' (by rw [← squareSym_dist g]; exact huv)
  · intro h u hu v hv huv
    exact h _ (hX ▸ Finset.mem_image_of_mem _ hu) _ (hX ▸ Finset.mem_image_of_mem _ hv)
      (by rw [squareSym_dist]; exact huv)

lemma goodOn_spin {t : ℝ} {X : Finset LatticeSite} (u v : M.G) (q : LatticeSite → M.G) :
    GoodOn M t X (fun x => u * q x * v) ↔ GoodOn M t X q := by
  unfold GoodOn latBondChord
  simp only [chordDist_mul_right, chordDist_mul_left]

lemma goodOn_congr {t : ℝ} {X : Finset LatticeSite} {q q' : LatticeSite → M.G}
    (h : ∀ x ∈ X, q x = q' x) : GoodOn M t X q ↔ GoodOn M t X q' := by
  unfold GoodOn latBondChord
  refine forall_congr' fun e => forall_congr' fun h1 => forall_congr' fun h2 => ?_
  rw [h _ h1, h _ h2]

lemma goodOnTorus_congr {n : ℕ} [NeZero n] {t : ℝ} {X : Finset (TorusSite n)} {V V' : TorusConfig M n}
    (h : ∀ x ∈ X, V x = V' x) : GoodOnTorus M n t X V ↔ GoodOnTorus M n t X V' := by
  unfold GoodOnTorus
  refine forall_congr' fun e => forall_congr' fun h1 => forall_congr' fun h2 => ?_
  have h3 : ∀ W : TorusConfig M n, torusBondChord M n W e = M.chordDist (W (bondEnd1 e)) (W (bondEnd2 e)) :=
    fun W => rfl
  rw [h3, h3, h _ h1, h _ h2]

lemma continuous_chord (M : PCMGroupRep) : Continuous fun p : M.G × M.G => M.chordDist p.1 p.2 := by
  unfold PCMGroupRep.chordDist frobNormSq frobInner
  have h1 : Continuous fun p : M.G × M.G => M.ρ p.1 - M.ρ p.2 :=
    (M.ρ_continuous.comp continuous_fst).sub (M.ρ_continuous.comp continuous_snd)
  exact Real.continuous_sqrt.comp (Complex.continuous_re.comp
    ((h1.matrix_conjTranspose.matrix_mul h1).matrix_trace))

lemma measurable_chord {S : Type} (x y : S) :
    Measurable fun q : S → M.G => M.chordDist (q x) (q y) :=
  Continuous.measurable2 (c := fun u v : M.G => M.chordDist u v) (continuous_chord M)
    (measurable_pi_apply x) (measurable_pi_apply y)

lemma measurableSet_goodOn (t : ℝ) (X : Finset LatticeSite) :
    MeasurableSet {q : LatticeSite → M.G | GoodOn M t X q} := by
  unfold GoodOn
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun e => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_chord _ _) measurable_const

lemma measurableSet_goodOnTorus (n : ℕ) [NeZero n] (t : ℝ) (X : Finset (TorusSite n)) :
    MeasurableSet {V : TorusConfig M n | GoodOnTorus M n t X V} := by
  unfold GoodOnTorus
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun e => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_chord (bondEnd1 e) (bondEnd2 e)) measurable_const

lemma measurable_anchored {n : ℕ} (o : TorusSite n) :
    Measurable fun V : TorusConfig M n => anchoredCfg V o :=
  measurable_pi_iff.mpr fun x => measurable_pi_apply (o + projTorus n x)

lemma small_of_good {t : ℝ} (ht : 0 < t) {X : Finset LatticeSite} {q : LatticeSite → M.G}
    (h : GoodOn M t X q) : SmallOn M (4 * t) X q := fun e h1 h2 => by
  have := h e h1 h2; linarith

lemma levelPeriod_two {L : ℕ} {Cadm H : ℝ} {n : ℕ} (hn : LevelPeriod M L Cadm H n) : 2 ≤ n := by
  obtain ⟨⟨p, hp, rfl⟩, -⟩ := hn
  calc 2 ≤ 2 ^ 2 := by norm_num
    _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp

namespace Terms

variable {t : ℝ} {R : ℕ} {A cap A' cap' : ℝ} {I : Type}

section

variable (𝒯 : Terms M T t R A cap A' cap' I)

lemma fib_image (X : Finset LatticeSite) (s : ℕ) (g : Fin 8) :
    𝒯.fib (X.image (squareSym g), s) = 𝒯.fib (X, s) := by
  have hinv : (X.image (squareSym g)).image (squareSym (turnInv g)) = X := by
    rw [image_sym_sym, turnInv_mul]
    exact Finset.image_id' (s := X)
  ext i
  rw [mem_fib, mem_fib, Prod.mk.injEq, Prod.mk.injEq]
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · rw [← hinv, ← h, 𝒯.sq]
  · rw [← h, 𝒯.sq]

lemma f_le (ht : 0 < t) (k : Option ℕ) (i : I) {q : LatticeSite → M.G}
    (hq : GoodOn M t (𝒯.supp i) q) : |𝒯.f k i q| ≤ 𝒯.N i :=
  (𝒯.f_bound k i).abs_le (small_of_good ht hq)

lemma K_nonneg (i : I) : 0 ≤ 𝒯.K i := (abs_nonneg _).trans (𝒯.g_le none i fun _ => 1)

lemma dif_le (ht : 0 < t) (i : I) (q : LatticeSite → M.G) : |𝒯.dif i q| ≤ 𝒯.K i + 𝒯.N i := by
  unfold dif
  refine (abs_sub _ _).trans (add_le_add (𝒯.g_le none i q) ?_)
  split_ifs with h
  · exact 𝒯.f_le ht none i h
  · rw [abs_zero]; exact 𝒯.N_nonneg i

lemma wdif_le (ht : 0 < t) (n : ℕ) [NeZero n] (o : TorusSite n) (i : I) (V : TorusConfig M n) :
    |𝒯.wdif n o i V| ≤ 𝒯.K i + 𝒯.N i := by
  unfold wdif
  refine (abs_sub _ _).trans (add_le_add (𝒯.g_le _ i _) ?_)
  split_ifs with h
  · exact 𝒯.f_le ht _ i (goodOn_of_torus h)
  · rw [abs_zero]; exact 𝒯.N_nonneg i

lemma local_comp {f : (LatticeSite → M.G) → ℝ} {n : ℕ} {X : Finset LatticeSite}
    (hf : DependsOnSites X f) (o : TorusSite n) {V V' : TorusConfig M n}
    (h : ∀ x ∈ X.image (place o), V x = V' x) : f (anchoredCfg V o) = f (anchoredCfg V' o) :=
  hf _ _ fun _ hx => h _ (Finset.mem_image_of_mem _ hx)

end

/-! ### 2. The regular family -/

section

variable {P H : ℝ} (𝒯 : Terms M T (terminalCutoff P H) (levelRad H) A cap A' cap' I)

theorem err_reg (ht : 0 < terminalCutoff P H) (L : ℕ) (Cadm : ℝ) :
    𝒯.err.Reg T L Cadm P H A cap where
  bulk_shape X s h := by
    obtain ⟨i, hi⟩ : (𝒯.fib (X, s)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      exact h (by funext q; simp [err, h0])
    have h2 := 𝒯.shape i
    rwa [𝒯.supp_of_fib hi, 𝒯.load_of_fib hi] at h2
  bulk_local X s q q' h := by
    refine Finset.sum_congr rfl fun i hi => 𝒯.f_local none i q q' ?_
    rwa [(𝒯.supp_of_fib hi)]
  bulk_meas X s := Finset.measurable_sum _ fun i _ => 𝒯.f_meas none i
  bulk_spin X s u v q := Finset.sum_congr rfl fun i _ => 𝒯.f_spin none i u v q
  bulk_square X s g q := by
    change ∑ i ∈ 𝒯.fib (X.image (squareSym g), s), _ = ∑ i ∈ 𝒯.fib (X, s), _
    rw [fib_image]
    exact Finset.sum_congr rfl fun i _ => (𝒯.f_sym none i g q).symm
  bulk_bound := by
    refine ⟨fun l => ∑ i ∈ 𝒯.fib l, 𝒯.N i, fun l => Finset.sum_nonneg fun i _ => 𝒯.N_nonneg i,
      fun X s => C8Bound.sum _ fun i hi => ?_, fun Λ => ?_⟩
    · have h1 := 𝒯.f_bound none i
      rwa [(𝒯.supp_of_fib hi)] at h1
    · refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_)) (sum_fiber_le (fun i => (𝒯.supp i, 𝒯.load i)) 𝒯.fib
        (fun l i => 𝒯.mem_fib) (fun i => Real.exp (A * 𝒯.load i) * 𝒯.N i) 𝒯.N_sum Λ)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [← (𝒯.load_of_fib hi)]
  wind_shape n _ hn o X s h := by
    have hs : ¬IsShort n (levelRad H) s := fun h0 => h (by funext V; simp [err, h0])
    obtain ⟨i, hi⟩ : (𝒯.wfib o (X, s)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      exact h (by funext V; simp [err, h0])
    have h2 := 𝒯.shape i
    have h3 := 𝒯.load_of_wfib hi
    simp only at h3
    rw [h3] at h2
    rw [← 𝒯.supp_of_wfib hi]
    exact ⟨h2.1, hs, Finset.mem_image.mpr ⟨_, h2.2.1, place_zero o⟩,
      torusConnected_image (levelPeriod_two hn) h2.2.2.1 o, h2.2.2.2.image_torus o⟩
  wind_local n _ _ o X s V V' h := by
    simp only [err]
    split_ifs
    · rfl
    · refine Finset.sum_congr rfl fun i hi => local_comp (𝒯.f_local _ i) o ?_
      rwa [(𝒯.supp_of_wfib hi)]
  wind_meas n _ _ o X s := by
    simp only [err]
    split_ifs
    · exact measurable_const
    · exact Finset.measurable_sum _ fun i _ => (𝒯.f_meas _ i).comp (measurable_anchored o)
  wind_bound n _ _ o := by
    refine ⟨fun l => ∑ i ∈ 𝒯.wfib o l, 𝒯.N i, fun l => Finset.sum_nonneg fun i _ => 𝒯.N_nonneg i,
      fun X s => ?_, fun Λ => ?_⟩
    · simp only [err]
      split_ifs
      · exact C8Bound.zero (Finset.sum_nonneg fun i _ => 𝒯.N_nonneg i)
      · refine C8Bound.sum _ fun i hi => ?_
        have h1 := (𝒯.f_bound (some n) i).pullback
          (dist := fun x => (torusSiteDist n o x : ℝ))
          (dom := {V | SmallOnTorus M n (4 * terminalCutoff P H) X V}) (place o) (fun x => ⟨by positivity,
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
              (by linarith [dist_place_le o x]) 8) ht.le⟩) fun V hV => smallOn_of_torus (by
                rw [(𝒯.supp_of_wfib hi)]; exact hV)
        exact h1
    · refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_)) (sum_fiber_le
        (fun i => ((𝒯.supp i).image (place o), 𝒯.load i)) (𝒯.wfib o)
        (fun l i => 𝒯.mem_wfib) (fun i => Real.exp (A * 𝒯.load i) * 𝒯.N i) 𝒯.N_sum Λ)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [← (𝒯.load_of_wfib hi)]

lemma err_square : 𝒯.err.SquareShape := fun X s h g => by
  obtain ⟨i, hi⟩ : (𝒯.fib (X, s)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    exact h (by funext q; simp [err, h0])
  rw [← (𝒯.supp_of_fib hi)]
  exact 𝒯.sq i g

lemma err_normalized : 𝒯.err.Normalized T := fun X s => by
  refine ⟨Finset.sum_eq_zero fun i _ => 𝒯.f_one i, fun A₁ A₂ => ?_⟩
  have h : (fun θ : ℝ => 𝒯.err.bulk X s
      (fun x => expG M T (fun a => θ * ((x.1 : ℝ) * A₁ a + (x.2 : ℝ) * A₂ a)))) =
      fun θ => ∑ i ∈ 𝒯.fib (X, s), 𝒯.f none i (affCfg M T A₁ A₂ θ) := rfl
  rw [h, iteratedDeriv_fun_sum fun i _ => (𝒯.f_aff i A₁ A₂).1]
  exact Finset.sum_eq_zero fun i _ => (𝒯.f_aff i A₁ A₂).2

/-! ### 3. The corrections -/

theorem corr_isCorrection (ht : 0 < terminalCutoff P H) (L : ℕ) (Cadm : ℝ) :
    𝒯.corr.IsCorrection L Cadm P H A' cap' where
  bulk_shape X s h := by
    obtain ⟨i, hi⟩ : (𝒯.fib (X, s)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      exact h (by funext q; simp [corr, h0])
    have h2 := 𝒯.shape i
    rwa [𝒯.supp_of_fib hi, 𝒯.load_of_fib hi] at h2
  bulk_local X s q q' h := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← (𝒯.supp_of_fib hi)] at h
    unfold dif
    rw [𝒯.g_local none i q q' h, 𝒯.f_local none i q q' h]
    simp only [goodOn_congr h]
  bulk_meas X s := Finset.measurable_sum _ fun i _ => (𝒯.g_meas none i).sub
    (Measurable.ite (measurableSet_goodOn _ _) (𝒯.f_meas none i) measurable_const)
  bulk_spin X s u v q := Finset.sum_congr rfl fun i _ => by
    unfold dif
    rw [𝒯.g_spin, 𝒯.f_spin]
    simp only [goodOn_spin]
  bulk_square X s g q := by
    change ∑ i ∈ 𝒯.fib (X.image (squareSym g), s), _ = ∑ i ∈ 𝒯.fib (X, s), _
    rw [fib_image]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold dif
    rw [𝒯.g_sym, 𝒯.f_sym]
    simp only [goodOn_sym g (𝒯.sq i g)]
  bulk_bad X s q h := Finset.sum_eq_zero fun i hi => by
    rw [← (𝒯.supp_of_fib hi)] at h
    unfold dif
    rw [ite_eq_left h, 𝒯.g_eq none i q h, sub_self]
  bulk_bound := by
    refine ⟨fun l => ∑ i ∈ 𝒯.fib l, (𝒯.K i + 𝒯.N i), fun l => Finset.sum_nonneg fun i _ =>
      add_nonneg (𝒯.K_nonneg i) (𝒯.N_nonneg i), fun X s q => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => 𝒯.dif_le ht i q), fun Λ => ?_⟩
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_)) (sum_fiber_le
      (fun i => (𝒯.supp i, 𝒯.load i)) 𝒯.fib
      (fun l i => 𝒯.mem_fib) (fun i => Real.exp (A' * 𝒯.load i) * (𝒯.K i + 𝒯.N i)) 𝒯.K_sum Λ)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [← (𝒯.load_of_fib hi)]
  wind_shape n hn0 hn o X s h := by
    have hs : ¬IsShort n (levelRad H) s := fun h0 => h (by funext V; simp [corr, h0])
    obtain ⟨i, hi⟩ : (𝒯.wfib o (X, s)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      exact h (by funext V; simp [corr, h0])
    have h2 := 𝒯.shape i
    have h3 := 𝒯.load_of_wfib hi
    simp only at h3
    rw [h3] at h2
    rw [← 𝒯.supp_of_wfib hi]
    exact ⟨h2.1, hs, Finset.mem_image.mpr ⟨_, h2.2.1, place_zero o⟩,
      torusConnected_image (levelPeriod_two hn) h2.2.2.1 o, h2.2.2.2.image_torus o⟩
  wind_local n hn0 _ o X s V V' h := by
    simp only [corr, dite_eq_right (NeZero.ne n)]
    split_ifs
    · rfl
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [← (𝒯.supp_of_wfib hi)] at h
      unfold wdif
      rw [local_comp (𝒯.g_local _ i) o h, local_comp (𝒯.f_local _ i) o h]
      simp only [goodOnTorus_congr h]
  wind_meas n hn0 _ o X s := by
    simp only [corr, dite_eq_right (NeZero.ne n)]
    split_ifs
    · exact measurable_const
    · exact Finset.measurable_sum _ fun i _ => ((𝒯.g_meas _ i).comp (measurable_anchored o)).sub
        (Measurable.ite (measurableSet_goodOnTorus _ _ _) ((𝒯.f_meas _ i).comp (measurable_anchored o))
          measurable_const)
  wind_bad n hn0 _ o X s V h := by
    simp only [corr, dite_eq_right (NeZero.ne n)]
    split_ifs
    · rfl
    · refine Finset.sum_eq_zero fun i hi => ?_
      rw [← (𝒯.supp_of_wfib hi)] at h
      unfold wdif
      rw [ite_eq_left h, 𝒯.g_eq _ i _ (goodOn_of_torus h), sub_self]
  wind_bound n hn0 _ o := by
    refine ⟨fun l => ∑ i ∈ 𝒯.wfib o l, (𝒯.K i + 𝒯.N i), fun l => Finset.sum_nonneg fun i _ =>
      add_nonneg (𝒯.K_nonneg i) (𝒯.N_nonneg i), fun X s V => ?_, fun Λ => ?_⟩
    · simp only [corr, dite_eq_right (NeZero.ne n)]
      split_ifs
      · rw [abs_zero]
        exact Finset.sum_nonneg fun i _ => add_nonneg (𝒯.K_nonneg i) (𝒯.N_nonneg i)
      · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => 𝒯.wdif_le ht n o i V)
    · refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_)) (sum_fiber_le
        (fun i => ((𝒯.supp i).image (place o), 𝒯.load i)) (𝒯.wfib o)
        (fun l i => 𝒯.mem_wfib) (fun i => Real.exp (A' * 𝒯.load i) * (𝒯.K i + 𝒯.N i)) 𝒯.K_sum Λ)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [← (𝒯.load_of_wfib hi)]

end

/-! ### 4. The identity on the torus -/

section

variable (𝒯 : Terms M T t R A cap A' cap' I)

lemma sum_N_le (hA : 0 ≤ A) (S : Finset I) : ∑ i ∈ S, 𝒯.N i ≤ cap :=
  (Finset.sum_le_sum fun i _ => le_mul_of_one_le_left (𝒯.N_nonneg i)
    (Real.one_le_exp (mul_nonneg hA (Nat.cast_nonneg _)))).trans (𝒯.N_sum S)

lemma sum_K_le (hA' : 0 ≤ A') (S : Finset I) : ∑ i ∈ S, (𝒯.K i + 𝒯.N i) ≤ cap' :=
  (Finset.sum_le_sum fun i _ => le_mul_of_one_le_left (add_nonneg (𝒯.K_nonneg i) (𝒯.N_nonneg i))
    (Real.one_le_exp (mul_nonneg hA' (Nat.cast_nonneg _)))).trans (𝒯.K_sum S)

lemma summable_of_abs_le {w : I → ℝ} {b : I → ℝ} {c : ℝ} (h : ∀ i, |w i| ≤ b i)
    (hc : ∀ S : Finset I, ∑ i ∈ S, b i ≤ c) : Summable w :=
  Summable.of_norm_bounded (summable_of_sum_le (fun i => (abs_nonneg _).trans (h i)) hc) h

lemma summable_g (hA' : 0 ≤ A') (k : Option ℕ) (q : LatticeSite → M.G) : Summable fun i => 𝒯.g k i q :=
  summable_of_abs_le (fun i => (𝒯.g_le k i q).trans (le_add_of_nonneg_right (𝒯.N_nonneg i)))
    (𝒯.sum_K_le hA')

lemma anchor_split (ht : 0 < t) (hA : 0 ≤ A) (hA' : 0 ≤ A') (n : ℕ) [hn : NeZero n] (V : TorusConfig M n)
    (o : TorusSite n) :
    ∑' i, 𝒯.g (some n) i (anchoredCfg V o) = 𝒯.err.anchorSum R n t V o +
      ((∑' l : Finset LatticeSite × ℕ, if IsShort n R l.2 then 𝒯.corr.bulk l.1 l.2 (anchoredCfg V o) else 0) +
        ∑' l : Finset (TorusSite n) × ℕ, 𝒯.corr.wind n o l.1 l.2 V) := by
  set q := anchoredCfg V o with hq
  let b1 : I → ℝ := fun i => if IsShort n R (𝒯.load i) ∧ GoodOn M t (𝒯.supp i) q then 𝒯.f none i q else 0
  let b2 : I → ℝ := fun i => if GoodOnTorus M n t ((𝒯.supp i).image (place o)) V then
    (if IsShort n R (𝒯.load i) then 0 else 𝒯.f (some n) i q) else 0
  let d1 : I → ℝ := fun i => if IsShort n R (𝒯.load i) then 𝒯.dif i q else 0
  let d2 : I → ℝ := fun i => if IsShort n R (𝒯.load i) then 0 else 𝒯.wdif n o i V
  have hb1 : ∀ i, |b1 i| ≤ 𝒯.N i := fun i => by
    simp only [b1]; split_ifs with h
    · exact 𝒯.f_le ht none i h.2
    · rw [abs_zero]; exact 𝒯.N_nonneg i
  have hb2 : ∀ i, |b2 i| ≤ 𝒯.N i := fun i => by
    simp only [b2]; split_ifs with h h'
    · rw [abs_zero]; exact 𝒯.N_nonneg i
    · exact 𝒯.f_le ht _ i (goodOn_of_torus h)
    · rw [abs_zero]; exact 𝒯.N_nonneg i
  have h0 : ∀ i, 0 ≤ 𝒯.K i + 𝒯.N i := fun i => add_nonneg (𝒯.K_nonneg i) (𝒯.N_nonneg i)
  have hd1 : ∀ i, |d1 i| ≤ 𝒯.K i + 𝒯.N i := fun i => by
    simp only [d1]; split_ifs
    · exact 𝒯.dif_le ht i q
    · rw [abs_zero]; exact h0 i
  have hd2 : ∀ i, |d2 i| ≤ 𝒯.K i + 𝒯.N i := fun i => by
    simp only [d2]; split_ifs
    · rw [abs_zero]; exact h0 i
    · exact 𝒯.wdif_le ht n o i V
  have sb1 := summable_of_abs_le hb1 (𝒯.sum_N_le hA)
  have sb2 := summable_of_abs_le hb2 (𝒯.sum_N_le hA)
  have sd1 := summable_of_abs_le hd1 (𝒯.sum_K_le hA')
  have sd2 := summable_of_abs_le hd2 (𝒯.sum_K_le hA')
  have hsplit : ∀ i, 𝒯.g (some n) i q = (b1 i + b2 i) + (d1 i + d2 i) := fun i => by
    simp only [b1, b2, d1, d2, dif, wdif]
    by_cases hs : IsShort n R (𝒯.load i)
    · rw [(𝒯.short n i hs).2]
      simp only [hs, true_and, ite_true, ite_self]
      ring
    · simp only [hs, false_and, ite_false]
      ring
  have e1 : ∑' l : Finset LatticeSite × ℕ, (if IsShort n R l.2 ∧ GoodOn M t l.1 q then
      𝒯.err.bulk l.1 l.2 q else 0) = ∑' i, b1 i := by
    rw [← tsum_fiber (fun i => (𝒯.supp i, 𝒯.load i)) 𝒯.fib (fun l i => 𝒯.mem_fib) sb1]
    refine tsum_congr fun l => ?_
    have h1 : ∀ i ∈ 𝒯.fib l, b1 i = if IsShort n R l.2 ∧ GoodOn M t l.1 q then 𝒯.f none i q else 0 :=
      fun i hi => by simp only [b1, ← (𝒯.mem_fib).mp hi]
    rw [Finset.sum_congr rfl h1]
    split_ifs
    · rfl
    · simp
  have e2 : ∑' l : Finset (TorusSite n) × ℕ, (if GoodOnTorus M n t l.1 V then
      𝒯.err.wind n o l.1 l.2 V else 0) = ∑' i, b2 i := by
    rw [← tsum_fiber (fun i => ((𝒯.supp i).image (place o), 𝒯.load i)) (𝒯.wfib o)
      (fun l i => 𝒯.mem_wfib) sb2]
    refine tsum_congr fun l => ?_
    have h1 : ∀ i ∈ 𝒯.wfib o l, b2 i = if GoodOnTorus M n t l.1 V then
        (if IsShort n R l.2 then 0 else 𝒯.f (some n) i q) else 0 :=
      fun i hi => by simp only [b2, ← (𝒯.mem_wfib).mp hi]
    rw [Finset.sum_congr rfl h1]
    simp only [err]
    split_ifs
    · simp
    · rfl
    · simp
  have e3 : ∑' l : Finset LatticeSite × ℕ, (if IsShort n R l.2 then 𝒯.corr.bulk l.1 l.2 q else 0) =
      ∑' i, d1 i := by
    rw [← tsum_fiber (fun i => (𝒯.supp i, 𝒯.load i)) 𝒯.fib (fun l i => 𝒯.mem_fib) sd1]
    refine tsum_congr fun l => ?_
    have h1 : ∀ i ∈ 𝒯.fib l, d1 i = if IsShort n R l.2 then 𝒯.dif i q else 0 :=
      fun i hi => by simp only [d1, ← (𝒯.mem_fib).mp hi]
    rw [Finset.sum_congr rfl h1]
    split_ifs
    · rfl
    · simp
  have e4 : ∑' l : Finset (TorusSite n) × ℕ, 𝒯.corr.wind n o l.1 l.2 V = ∑' i, d2 i := by
    rw [← tsum_fiber (fun i => ((𝒯.supp i).image (place o), 𝒯.load i)) (𝒯.wfib o)
      (fun l i => 𝒯.mem_wfib) sd2]
    refine tsum_congr fun l => ?_
    have h1 : ∀ i ∈ 𝒯.wfib o l, d2 i = if IsShort n R l.2 then 0 else 𝒯.wdif n o i V :=
      fun i hi => by simp only [d2, ← (𝒯.mem_wfib).mp hi]
    rw [Finset.sum_congr rfl h1]
    simp only [corr, dite_eq_right hn.out]
    split_ifs
    · simp
    · rfl
  unfold ErrFamily.anchorSum
  rw [e1, e2, e3, e4, ← sb1.tsum_add sb2, ← sd1.tsum_add sd2, ← (sb1.add sb2).tsum_add (sd1.add sd2)]
  exact tsum_congr hsplit

theorem sum_split (ht : 0 < t) (hA : 0 ≤ A) (hA' : 0 ≤ A') (n : ℕ) [NeZero n] (V : TorusConfig M n) :
    ∑ o, ∑' i, 𝒯.g (some n) i (anchoredCfg V o) = 𝒯.err.torusSum R n t V + 𝒯.corr.bareSum R n V := by
  unfold ErrFamily.torusSum ErrFamily.bareSum
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun o _ => 𝒯.anchor_split ht hA hA' n V o

end

/-! ### 5. Two collections -/

lemma sum_sumType_le {I J : Type} {w : I ⊕ J → ℝ} {c c' : ℝ}
    (h : ∀ S : Finset I, ∑ i ∈ S, w (.inl i) ≤ c) (h' : ∀ S : Finset J, ∑ j ∈ S, w (.inr j) ≤ c')
    (S : Finset (I ⊕ J)) : ∑ i ∈ S, w i ≤ c + c' := by
  rw [← Finset.toLeft_disjSum_toRight (u := S), Finset.sum_disjSum]
  exact add_le_add (h _) (h' _)

/-- Two collections of terms together. -/
def add {cap₁ cap₂ cap₁' cap₂' : ℝ} {I J : Type} (𝒮 : Terms M T t R A cap₁ A' cap₁' I)
    (𝒰 : Terms M T t R A cap₂ A' cap₂' J) : Terms M T t R A (cap₁ + cap₂) A' (cap₁' + cap₂') (I ⊕ J) where
  supp := Sum.elim 𝒮.supp 𝒰.supp
  load := Sum.elim 𝒮.load 𝒰.load
  f k := Sum.elim (𝒮.f k) (𝒰.f k)
  g k := Sum.elim (𝒮.g k) (𝒰.g k)
  N := Sum.elim 𝒮.N 𝒰.N
  K := Sum.elim 𝒮.K 𝒰.K
  shape := Sum.rec 𝒮.shape 𝒰.shape
  fin X s := by
    refine (((𝒮.fin X s).image Sum.inl).union ((𝒰.fin X s).image Sum.inr)).subset ?_
    rintro (i | j) h
    · exact Or.inl ⟨i, h, rfl⟩
    · exact Or.inr ⟨j, h, rfl⟩
  sq := Sum.rec 𝒮.sq 𝒰.sq
  short n := Sum.rec (𝒮.short n) (𝒰.short n)
  f_local k := Sum.rec (𝒮.f_local k) (𝒰.f_local k)
  g_local k := Sum.rec (𝒮.g_local k) (𝒰.g_local k)
  f_meas k := Sum.rec (𝒮.f_meas k) (𝒰.f_meas k)
  g_meas k := Sum.rec (𝒮.g_meas k) (𝒰.g_meas k)
  f_spin k := Sum.rec (𝒮.f_spin k) (𝒰.f_spin k)
  g_spin k := Sum.rec (𝒮.g_spin k) (𝒰.g_spin k)
  f_sym k := Sum.rec (𝒮.f_sym k) (𝒰.f_sym k)
  g_sym k := Sum.rec (𝒮.g_sym k) (𝒰.g_sym k)
  N_nonneg := Sum.rec 𝒮.N_nonneg 𝒰.N_nonneg
  f_bound k := Sum.rec (𝒮.f_bound k) (𝒰.f_bound k)
  N_sum := sum_sumType_le 𝒮.N_sum 𝒰.N_sum
  g_le k := Sum.rec (𝒮.g_le k) (𝒰.g_le k)
  K_sum := sum_sumType_le 𝒮.K_sum 𝒰.K_sum
  g_eq k := Sum.rec (𝒮.g_eq k) (𝒰.g_eq k)
  f_one := Sum.rec 𝒮.f_one 𝒰.f_one
  f_aff := Sum.rec 𝒮.f_aff 𝒰.f_aff

lemma tsum_add {cap₁ cap₂ cap₁' cap₂' : ℝ} {I J : Type} (hA' : 0 ≤ A') (𝒮 : Terms M T t R A cap₁ A' cap₁' I)
    (𝒰 : Terms M T t R A cap₂ A' cap₂' J) (k : Option ℕ) (q : LatticeSite → M.G) :
    ∑' i, (𝒮.add 𝒰).g k i q = ∑' i, 𝒮.g k i q + ∑' j, 𝒰.g k j q :=
  Summable.tsum_sum (f := fun i => (𝒮.add 𝒰).g k i q) (𝒮.summable_g hA' k q) (𝒰.summable_g hA' k q)

end Terms

/-! ### 6. Winding labels of a given family -/

/-- Add the winding labels of `F` to `E`. -/
noncomputable def addWind (E F : ErrFamily M) : ErrFamily M :=
  ⟨E.bulk, fun n o X s V => E.wind n o X s V + F.wind n o X s V⟩

lemma addWind_reg {L : ℕ} {Cadm P H A B cap cap' : ℝ} {E F : ErrFamily M} (hAB : A ≤ B)
    (hE : E.Reg T L Cadm P H A cap) (hF : F.Reg T L Cadm P H B cap') (hcap' : 0 ≤ cap') :
    (addWind E F).Reg T L Cadm P H A (cap + cap') where
  bulk_shape := hE.bulk_shape
  bulk_local := hE.bulk_local
  bulk_meas := hE.bulk_meas
  bulk_spin := hE.bulk_spin
  bulk_square := hE.bulk_square
  bulk_bound := by
    obtain ⟨N, h1, h2, h3⟩ := hE.bulk_bound
    exact ⟨N, h1, h2, fun S => (h3 S).trans (by linarith)⟩
  wind_shape n _ hn o X s h := by
    by_cases h1 : E.wind n o X s = 0
    · refine hF.wind_shape n hn o X s fun h2 => h ?_
      funext V
      change E.wind n o X s V + F.wind n o X s V = 0
      rw [h1, h2]; simp
    · exact hE.wind_shape n hn o X s h1
  wind_local n _ hn o X s V V' h := by
    change E.wind n o X s V + F.wind n o X s V = E.wind n o X s V' + F.wind n o X s V'
    rw [hE.wind_local n hn o X s V V' h, hF.wind_local n hn o X s V V' h]
  wind_meas n _ hn o X s := (hE.wind_meas n hn o X s).add (hF.wind_meas n hn o X s)
  wind_bound n _ hn o := by
    obtain ⟨N, h1, h2, h3⟩ := hE.wind_bound n hn o
    obtain ⟨N', h1', h2', h3'⟩ := hF.wind_bound n hn o
    refine ⟨fun l => N l + N' l, fun l => add_nonneg (h1 l) (h1' l), fun X s => (h2 X s).add (h2' X s),
      fun S => ?_⟩
    simp only [mul_add, Finset.sum_add_distrib]
    refine add_le_add (h3 S) ((Finset.sum_le_sum fun l _ => ?_).trans (h3' S))
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hAB (Nat.cast_nonneg _))) (h1' l)

lemma summable_wind {L : ℕ} {Cadm P H A cap : ℝ} {F : ErrFamily M} (hA : 0 ≤ A)
    (ht : 0 < terminalCutoff P H)
    (hF : F.Reg T L Cadm P H A cap) (n : ℕ) [NeZero n] (hn : LevelPeriod M L Cadm H n) (V : TorusConfig M n)
    (o : TorusSite n) : Summable fun l : Finset (TorusSite n) × ℕ =>
      if GoodOnTorus M n (terminalCutoff P H) l.1 V then F.wind n o l.1 l.2 V else 0 := by
  obtain ⟨N, h1, h2, h3⟩ := hF.wind_bound n hn o
  refine Terms.summable_of_abs_le (b := N) (c := cap) (fun l => ?_) fun S =>
    (Finset.sum_le_sum fun l _ => le_mul_of_one_le_left (h1 l)
      (Real.one_le_exp (mul_nonneg hA (Nat.cast_nonneg _)))).trans (h3 S)
  split_ifs with h
  · exact (h2 l.1 l.2).abs_le (fun e he he' => by have := h e he he'; linarith)
  · rw [abs_zero]; exact h1 l

lemma addWind_torusSum {L : ℕ} {Cadm P H A B cap cap' : ℝ} {E F : ErrFamily M} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ht : 0 < terminalCutoff P H)
    (hE : E.Reg T L Cadm P H A cap) (hF : F.Reg T L Cadm P H B cap') (n : ℕ) [NeZero n]
    (hn : LevelPeriod M L Cadm H n) (R : ℕ) (V : TorusConfig M n) :
    (addWind E F).torusSum R n (terminalCutoff P H) V = E.torusSum R n (terminalCutoff P H) V +
      ∑ o : TorusSite n, ∑' l : Finset (TorusSite n) × ℕ,
        if GoodOnTorus M n (terminalCutoff P H) l.1 V then F.wind n o l.1 l.2 V else 0 := by
  unfold ErrFamily.torusSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun o _ => ?_
  unfold ErrFamily.anchorSum
  rw [add_assoc, ← (summable_wind hA ht hE n hn V o).tsum_add (summable_wind hB ht hF n hn V o)]
  congr 1
  refine tsum_congr fun l => ?_
  simp only [addWind]
  split_ifs <;> simp

end Extract

end PCMMassGap
