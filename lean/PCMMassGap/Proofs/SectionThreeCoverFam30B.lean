-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeCoverJoinAct30B
import Mathlib

/-!
# Section 3, the cover: the families of the density class as activity pairs

* `covAct`, `errAct`: the pairs of a cover family and of an error family, with their norms.
* `torusWeight_eq`, `setWeight_eq`, `bareSum_eq`: the torus sums of the class are sums over all loads of the
  torus activities.
* `ActPair.toCov`: a cover family from a pair, every label anchored at each of its sites with equal weight.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open Classical MeasureTheory

/-! ### 1. Torus sums of anchored families -/

lemma IsShort.lt {m R s : ℕ} (hR : 1 ≤ R) (h : IsShort m R s) : s < m := by
  unfold IsShort at h
  have h1 : s ≤ 64 * s * R := by
    calc s = s * 1 := (mul_one s).symm
      _ ≤ (64 * s) * R := Nat.mul_le_mul (by omega) hR
  omega

/-- A short label with the origin in its support is the lift of its placement. -/
lemma liftLabel_of_ok {m R : ℕ} [NeZero m] (o : TorusSite m) {l : LLab} (h : LLab.Ok R l)
    (h0 : ((0, 0) : LatticeSite) ∈ l.1.1) (hs : IsShort m R l.2) : liftLabel o (torLabel o l) = l := by
  have hS := latSmall_of_record hs h.2.2.2
  exact Prod.ext (Prod.ext (liftSet_image o hS h0) (liftBonds_image o hS h0 h.2.2.1)) rfl

/-- At one anchor, the sum over all short labels with a given placement is a sum over loads. -/
lemma anchored_tsum {M : PCMGroupRep} {R m : ℕ} [NeZero m] (hR : 1 ≤ R)
    {b : LLab → (LatticeSite → M.G) → ℝ}
    (hb : ∀ l q, b l q ≠ 0 → LLab.Ok R l ∧ ((0, 0) : LatticeSite) ∈ l.1.1) (V : TorusConfig M m)
    (S : Finset (TorusSite m)) (D : Finset (TorusBond m)) (o : TorusSite m) :
    ∑' l : LLab, (if IsShort m R l.2 ∧ l.1.1.image (fun x => o + projTorus m x) = S ∧
        l.1.2.image (fun e => (o + projTorus m e.1, e.2)) = D then b l (anchoredCfg V o) else 0) =
      ∑ s ∈ Finset.range m, if IsShort m R s ∧ o ∈ S ∧ GoodLift o ((S, D), s) then
        b (liftLabel o ((S, D), s)) (anchoredCfg V o) else 0 := by
  let lft : ℕ → LLab := fun s => liftLabel o ((S, D), s)
  have hinj : ∀ s ∈ Finset.range m, ∀ s' ∈ Finset.range m, lft s = lft s' → s = s' :=
    fun s _ s' _ h => congrArg Prod.snd h
  rw [tsum_eq_sum (s := (Finset.range m).image lft), Finset.sum_image hinj]
  · refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h0 : b (lft s) (anchoredCfg V o) = 0
    · rw [h0, ite_self, ite_self]
    · have hO := (hb _ _ h0).2
      have ho : o ∈ S := by
        have h1 := (mem_liftSet.mp hO).2
        rwa [torMap_zero] at h1
      have hiff : (IsShort m R (lft s).2 ∧ (lft s).1.1.image (fun x => o + projTorus m x) = S ∧
          (lft s).1.2.image (fun e => (o + projTorus m e.1, e.2)) = D) ↔
          (IsShort m R s ∧ o ∈ S ∧ GoodLift o ((S, D), s)) := by
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨h1, ho, Prod.ext (Prod.ext h2 h3) rfl⟩
        · rintro ⟨h1, -, h3⟩
          exact ⟨h1, congrArg (fun l => l.1.1) h3, congrArg (fun l => l.1.2) h3⟩
      by_cases hc : IsShort m R s ∧ o ∈ S ∧ GoodLift o ((S, D), s)
      · rw [ite_eq_left hc, ite_eq_left (hiff.mpr hc)]
      · rw [ite_eq_right hc, ite_eq_right fun h => hc (hiff.mp h)]
  · intro l hl
    by_contra h
    split_ifs at h with hc
    · obtain ⟨hOk, h0⟩ := hb l _ h
      refine hl (Finset.mem_image.mpr ⟨l.2, Finset.mem_range.mpr (hc.1.lt hR), ?_⟩)
      have h2 : torLabel o l = ((S, D), l.2) := Prod.ext (Prod.ext hc.2.1 hc.2.2) rfl
      simp only [lft]
      rw [← h2]
      exact liftLabel_of_ok o hOk h0 hc.1
    · exact h rfl

/-- The torus sum of an anchored family is the sum over all loads of the torus activities. -/
lemma anchoredAct_tsum {M : PCMGroupRep} {R m : ℕ} [NeZero m] (hR : 1 ≤ R)
    {b : LLab → (LatticeSite → M.G) → ℝ} {W : ∀ m : ℕ, TLab m → TorusConfig M m → ℝ}
    (hb : ∀ l q, b l q ≠ 0 → LLab.Ok R l ∧ ((0, 0) : LatticeSite) ∈ l.1.1)
    (hWs : ∀ l V, W m l V ≠ 0 → ¬IsShort m R l.2) (V : TorusConfig M m) (S : Finset (TorusSite m))
    (D : Finset (TorusBond m)) (hW : Summable fun s : ℕ => W m ((S, D), s) V) :
    ∑' s : ℕ, (anchoredAct R b W).tor m ((S, D), s) V =
      (∑ o : TorusSite m, ∑' l : LLab, if IsShort m R l.2 ∧
        l.1.1.image (fun x => o + projTorus m x) = S ∧
        l.1.2.image (fun e => (o + projTorus m e.1, e.2)) = D then b l (anchoredCfg V o) else 0) +
      ∑' s : ℕ, W m ((S, D), s) V := by
  simp only [anchored_tsum hR hb]
  rw [Finset.sum_comm]
  let f : ℕ → ℝ := fun s => ∑ o : TorusSite m, if IsShort m R s ∧ o ∈ S ∧ GoodLift o ((S, D), s) then
        b (liftLabel o ((S, D), s)) (anchoredCfg V o) else 0
  have hf : ∀ s ∉ Finset.range m, f s = 0 := fun s hs => Finset.sum_eq_zero fun o _ => by
    rw [ite_eq_right]
    exact fun h => hs (Finset.mem_range.mpr (h.1.lt hR))
  have h1 : ∀ s, (anchoredAct R b W).tor m ((S, D), s) V = f s + W m ((S, D), s) V := by
    intro s
    simp only [anchoredAct, f]
    split_ifs with hs
    · have h2 : W m ((S, D), s) V = 0 := by
        by_contra h; exact hWs _ V h hs
      rw [h2, add_zero, Finset.sum_filter, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
      have h3 : ∑ o ∈ Finset.univ.filter (fun o => ¬o ∈ S), (if IsShort m R s ∧ o ∈ S ∧
          GoodLift o ((S, D), s) then b (liftLabel o ((S, D), s)) (anchoredCfg V o) else 0) = 0 :=
        Finset.sum_eq_zero fun o ho => by
          rw [ite_eq_right]; exact fun h => (Finset.mem_filter.mp ho).2 h.2.1
      rw [h3, add_zero]
      refine Finset.sum_congr (by ext o; simp) fun o ho => ?_
      have ho' : o ∈ S := (Finset.mem_filter.mp ho).2
      by_cases hg : GoodLift o ((S, D), s)
      · rw [ite_eq_left hg, ite_eq_left ⟨hs, ho', hg⟩]
      · rw [ite_eq_right hg, ite_eq_right fun h => hg h.2.2]
    · rw [Finset.sum_eq_zero fun o _ => by rw [ite_eq_right]; exact fun h => hs h.1, zero_add]
  simp only [h1]
  rw [(summable_of_ne_finset_zero hf).tsum_add hW, tsum_eq_sum hf]

/-! ### 2. Cover families -/

/-- The activity pair of a cover family. -/
noncomputable def covAct {M : PCMGroupRep} (R : ℕ) (F : CovFamily M) : ActPair M :=
  anchoredAct R (fun l q => F.bulk l.1.1 l.1.2 l.2 q) (fun m l V => F.wind m l.1.1 l.1.2 l.2 V)

lemma cov_bulk_ok {M : PCMGroupRep} {L : ℕ} {Cadm H A cap : ℝ} {F : CovFamily M}
    (hF : F.Reg L Cadm H A cap) (l : LLab) (q : LatticeSite → M.G) (h : F.bulk l.1.1 l.1.2 l.2 q ≠ 0) :
    LLab.Ok (levelRad H) l ∧ ((0, 0) : LatticeSite) ∈ l.1.1 := by
  obtain ⟨h1, h2, -, h4, h5⟩ := hF.bulk_shape _ _ _ (fun h0 => h (by rw [h0]; rfl))
  exact ⟨⟨h1, ⟨_, h2⟩, h4, h5⟩, h2⟩

lemma cov_wind_ok {M : PCMGroupRep} {L : ℕ} {Cadm H A cap : ℝ} {F : CovFamily M}
    (hF : F.Reg L Cadm H A cap) (m : ℕ) [NeZero m] (hm : LevelPeriod M L Cadm H m) (l : TLab m)
    (V : TorusConfig M m) (h : F.wind m l.1.1 l.1.2 l.2 V ≠ 0) :
    TLab.Ok (levelRad H) l ∧ ¬IsShort m (levelRad H) l.2 := by
  obtain ⟨h1, h2, h3, -, h5, h6⟩ := hF.wind_shape m hm _ _ _ (fun h0 => h (by rw [h0]; rfl))
  exact ⟨⟨h1, h3, h5, h6⟩, h2⟩

theorem covAct_reg {M : PCMGroupRep} {L : ℕ} {Cadm H A A' cap : ℝ} {F : CovFamily M}
    (hF : F.Reg L Cadm H A' cap) (hA : A ≤ A') (hcap : 0 ≤ cap) :
    (covAct (levelRad H) F).Reg (levelRad H) (LevelPeriod M L Cadm H) A (cap + cap) := by
  have hexp : ∀ s : ℕ, Real.exp (A * s) ≤ Real.exp (A' * s) := fun s =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg s))
  obtain ⟨N, hN0, hN1, hN2⟩ := hF.bulk_bound
  refine anchoredAct_reg hcap (N := fun l => if LLab.Ok (levelRad H) l ∧ ((0, 0) : LatticeSite) ∈ l.1.1
    then N l else 0) ⟨cov_bulk_ok hF, fun l => hF.bulk_local _ _ _, fun l => hF.bulk_meas _ _ _,
      fun l => hF.bulk_spin _ _ _, fun l => hF.bulk_square _ _ _, fun l => ?_, fun l h => ?_,
      fun l q => ?_, fun Λ => ?_⟩ fun m _ hm => ?_
  · split_ifs; exacts [hN0 l, le_rfl]
  · by_contra h1; exact h (by rw [ite_eq_right h1])
  · by_cases h : F.bulk l.1.1 l.1.2 l.2 q = 0
    · rw [h, abs_zero]; split_ifs; exacts [hN0 l, le_rfl]
    · rw [ite_eq_left (cov_bulk_ok hF l q h)]; exact hN1 _ _ _ q
  · refine le_trans (Finset.sum_le_sum fun l _ => ?_) (hN2 Λ)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine mul_le_mul (hexp l.2) ?_ ?_ (Real.exp_pos _).le <;> split_ifs
    exacts [le_rfl, hN0 l, hN0 l, le_rfl]
  · obtain ⟨N', hN0', hN1', hN2'⟩ := hF.wind_bound m hm
    refine ⟨fun l => if TLab.Ok (levelRad H) l ∧ ¬IsShort m (levelRad H) l.2 then N' l else 0,
      cov_wind_ok hF m hm, fun l => hF.wind_local m hm _ _ _, fun l => hF.wind_meas m hm _ _ _,
      fun l => ?_, fun l h => ?_, fun l q => ?_, fun x Λ => ?_⟩
    · split_ifs; exacts [hN0' l, le_rfl]
    · by_contra h1; exact h (by rw [ite_eq_right h1])
    · by_cases h : F.wind m l.1.1 l.1.2 l.2 q = 0
      · rw [h, abs_zero]; split_ifs; exacts [hN0' l, le_rfl]
      · rw [ite_eq_left (cov_wind_ok hF m hm l q h)]; exact hN1' _ _ _ q
    · refine le_trans (Finset.sum_le_sum fun l _ => ?_) (hN2' x Λ)
      refine mul_le_mul (hexp l.2) ?_ ?_ (Real.exp_pos _).le <;> split_ifs
      exacts [le_rfl, hN0' l, hN0' l, le_rfl]

/-- The torus weight of a cover family is the sum over loads of its torus activities. -/
theorem torusWeight_eq {M : PCMGroupRep} {L : ℕ} {Cadm H A cap : ℝ} {F : CovFamily M}
    (hF : F.Reg L Cadm H A cap) (hA : 0 ≤ A) (hR : 1 ≤ levelRad H) (m : ℕ) [NeZero m]
    (hm : LevelPeriod M L Cadm H m) (V : TorusConfig M m) (S : Finset (TorusSite m))
    (D : Finset (TorusBond m)) :
    F.torusWeight (levelRad H) m V S D = ∑' s : ℕ, (covAct (levelRad H) F).tor m ((S, D), s) V := by
  refine (anchoredAct_tsum hR (W := fun m l V => F.wind m l.1.1 l.1.2 l.2 V) (cov_bulk_ok hF)
    (fun l V h => (cov_wind_ok hF m hm l V h).2) V S D ?_).symm
  obtain ⟨N', hN0', hN1', hN2'⟩ := hF.wind_bound m hm
  by_cases hS : S.Nonempty
  · obtain ⟨x, hx⟩ := hS
    refine Summable.of_norm_bounded (g := fun s => N' ((S, D), s)) ?_ fun s => hN1' _ _ _ V
    refine summable_of_sum_le (c := cap) (fun s => hN0' _) fun u => ?_
    have h1 := hN2' x (u.image fun s => ((S, D), s))
    rw [Finset.filter_true_of_mem (fun l hl => by
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hl; exact hx),
      Finset.sum_image (fun s _ s' _ h => (Prod.mk.inj h).2)] at h1
    refine (Finset.sum_le_sum fun s _ => ?_).trans h1
    exact le_mul_of_one_le_left (hN0' _) (Real.one_le_exp (by positivity))
  · refine (summable_zero (β := ℕ)).congr fun s => ?_
    by_contra h
    exact hS (cov_wind_ok hF m hm ((S, D), s) V (fun h0 => h h0.symm)).1.2.1

/-! ### 3. A cover family from a pair -/

/-- A cover family from an activity pair. Every bulk label is anchored at each of its sites with weight
`1 / |S|`. -/
noncomputable def ActPair.toCov {M : PCMGroupRep} (R : ℕ) (P : ActPair M) : CovFamily M where
  bulk S D s q := if ((0, 0) : LatticeSite) ∈ S then ((S.card : ℝ))⁻¹ * P.lat ((S, D), s) q else 0
  wind m S D s V := if IsShort m R s then 0 else P.tor m ((S, D), s) V

theorem toCov_reg_of_periods {M : PCMGroupRep} {L : ℕ} {Cadm H A w : ℝ} {P : ActPair M}
    (hP : P.Reg (levelRad H) (LevelPeriod M L Cadm H) A w)
    (hD : ∀ l q, P.lat l q ≠ 0 → l.1.2.Nonempty) (hD' : ∀ m, LevelPeriod M L Cadm H m → ∀ (l : TLab m) V, P.tor m l V ≠ 0 → l.1.2.Nonempty) :
    (P.toCov (levelRad H)).Reg L Cadm H A w := by
  constructor
  · intro S D s h
    obtain ⟨q, hq⟩ := Function.ne_iff.mp h
    simp only [ActPair.toCov, Pi.zero_apply] at hq
    split_ifs at hq with h0
    · have h1 := right_ne_zero_of_mul hq
      obtain ⟨h2, -, h4, h5⟩ := hP.lat_shape _ q h1
      exact ⟨h2, h0, hD _ q h1, h4, h5⟩
    · exact absurd rfl hq
  · intro S D s q q' h
    simp only [ActPair.toCov]
    rw [hP.lat_local ((S, D), s) q q' h]
  · intro S D s
    simp only [ActPair.toCov]
    split_ifs
    · exact (hP.lat_meas _).const_mul _
    · exact measurable_const
  · intro S D s u v q
    simp only [ActPair.toCov, hP.lat_spin]
  · intro S D s g q
    have h1 : ((0, 0) : LatticeSite) ∈ S.image (squareSym g) ↔ ((0, 0) : LatticeSite) ∈ S := by
      constructor
      · intro h
        obtain ⟨x, hx, hx'⟩ := Finset.mem_image.mp h
        rw [← squareSym_zero g] at hx'
        rwa [squareSym_injective g hx'] at hx
      · intro h
        rw [← squareSym_zero g]; exact Finset.mem_image_of_mem _ h
    have h2 := hP.lat_square ((S, D), s) g q
    unfold mapLabel at h2
    simp only [ActPair.toCov, h1, Finset.card_image_of_injective _ (squareSym_injective g), h2]
  · obtain ⟨N, h1, h2, h3, h4⟩ := hP.lat_bound
    refine ⟨fun l => if ((0, 0) : LatticeSite) ∈ l.1.1 then ((l.1.1.card : ℝ))⁻¹ * N l else 0,
      fun l => ?_, fun S D s q => ?_, fun Λ => ?_⟩
    · dsimp only; split_ifs
      · exact mul_nonneg (by positivity) (h1 l)
      · exact le_rfl
    · simp only [ActPair.toCov]
      split_ifs
      · rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (h3 _ q) (by positivity)
      · rw [abs_zero]
    · refine le_trans (le_of_eq ?_) (h4 (0, 0) Λ)
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ => ?_
      dsimp only
      split_ifs with h0
      · have h5 : (l.1.1.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨_, h0⟩).ne'
        field_simp
      · rw [mul_zero]
  · intro m _ hm S D s h
    obtain ⟨V, hV⟩ := Function.ne_iff.mp h
    simp only [ActPair.toCov, Pi.zero_apply] at hV
    split_ifs at hV with h0
    · exact absurd rfl hV
    · obtain ⟨h2, h3, h4, h5⟩ := hP.tor_shape m hm _ V hV
      exact ⟨h2, h0, h3, hD' m hm _ V hV, h4, h5⟩
  · intro m _ hm S D s V V' h
    simp only [ActPair.toCov]
    rw [hP.tor_local m hm ((S, D), s) V V' h]
  · intro m _ hm S D s
    simp only [ActPair.toCov]
    split_ifs
    · exact measurable_const
    · exact hP.tor_meas m hm _
  · intro m _ hm
    obtain ⟨N, h1, h2, h3, h4⟩ := hP.tor_bound m hm
    refine ⟨N, h1, fun S D s V => ?_, h4⟩
    simp only [ActPair.toCov]
    split_ifs
    · rw [abs_zero]; exact h1 _
    · exact h3 _ V

theorem toCov_reg {M : PCMGroupRep} {L : ℕ} {Cadm H A w : ℝ} {P : ActPair M}
    (hP : P.Reg (levelRad H) (LevelPeriod M L Cadm H) A w)
    (hD : ∀ l q, P.lat l q ≠ 0 → l.1.2.Nonempty) (hD' : ∀ m l V, P.tor m l V ≠ 0 → l.1.2.Nonempty) :
    (P.toCov (levelRad H)).Reg L Cadm H A w :=
  toCov_reg_of_periods hP hD fun m _ => hD' m

/-- A short label of the torus, seen from a good anchor, has the activity of its lift. -/
lemma ActPair.Reg.lat_lift {M : PCMGroupRep} {R : ℕ} {Per : ℕ → Prop} {A w : ℝ} {P : ActPair M}
    (hP : P.Reg R Per A w) {m : ℕ} [NeZero m] (hm : Per m) {o : TorusSite m} {l : TLab m}
    (hg : GoodLift o l) (hs : IsShort m R l.2) (V : TorusConfig M m) :
    P.lat (liftLabel o l) (anchoredCfg V o) = P.tor m l V := by
  have hB : BondsIn (liftLabel o l).1.2 (liftLabel o l).1.1 := liftBonds_in o _ _
  have key : LatSmall m (liftLabel o l).1.1 → P.lat (liftLabel o l) (anchoredCfg V o) = P.tor m l V := by
    intro h
    have h1 := hP.compat m hm o (liftLabel o l) V hs h hB
    rw [hg] at h1; exact h1.symm
  by_cases h1 : P.lat (liftLabel o l) (anchoredCfg V o) = 0
  · by_cases h2 : P.tor m l V = 0
    · rw [h1, h2]
    · exact key (latSmall_liftSet (torSmall_of_record hs (hP.tor_shape m hm l V h2).2.2.2) o)
  · exact key (latSmall_of_record hs (hP.lat_shape _ _ h1).2.2.2)

/-- A short label of the right shape has a good lift at each of its sites. -/
lemma goodLift_of_ok {m R : ℕ} [NeZero m] (hm : 4 ≤ m) {l : TLab m} (h : TLab.Ok R l)
    (hs : IsShort m R l.2) {o : TorusSite m} (ho : o ∈ l.1.1) : GoodLift o l := by
  have hS := torSmall_of_record hs h.2.2.2
  exact Prod.ext (Prod.ext (image_liftSet hS ho) (image_liftBonds hm hS ho h.2.2.1)) rfl

/-- The cover family of a pair has the torus activities of the pair. -/
lemma covAct_toCov {M : PCMGroupRep} {R : ℕ} {Per : ℕ → Prop} {A w : ℝ} {P : ActPair M}
    (hP : P.Reg R Per A w) {m : ℕ} [NeZero m] (hm : Per m) (hm4 : 4 ≤ m) (l : TLab m)
    (V : TorusConfig M m) : (covAct R (P.toCov R)).tor m l V = P.tor m l V := by
  simp only [covAct, anchoredAct, ActPair.toCov]
  split_ifs with hs
  · have h1 : ∀ o ∈ l.1.1.filter (fun o => GoodLift o l),
        (if ((0, 0) : LatticeSite) ∈ (liftLabel o l).1.1 then
          (((liftLabel o l).1.1.card : ℝ))⁻¹ * P.lat (((liftLabel o l).1.1, (liftLabel o l).1.2),
            (liftLabel o l).2) (anchoredCfg V o) else 0) = ((l.1.1.card : ℝ))⁻¹ * P.tor m l V := by
      intro o ho
      obtain ⟨ho, hg⟩ := Finset.mem_filter.mp ho
      have h0 : ((0, 0) : LatticeSite) ∈ (liftLabel o l).1.1 := zero_mem_liftSet ho
      rw [ite_eq_left h0, hP.lat_lift hm hg hs V]
      by_cases h2 : P.tor m l V = 0
      · rw [h2, mul_zero, mul_zero]
      · have h3 := latSmall_liftSet (torSmall_of_record hs (hP.tor_shape m hm l V h2).2.2.2) o
        have h4 : (torLabel o (liftLabel o l)).1.1 = l.1.1 := by rw [hg]
        have h5 : l.1.1.card = (liftLabel o l).1.1.card := by
          rw [← h4]; exact Finset.card_image_of_injOn (h3.injOn o)
        rw [h5]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    by_cases h2 : P.tor m l V = 0
    · rw [h2, mul_zero, mul_zero]
    · have hOk := hP.tor_shape m hm l V h2
      rw [Finset.filter_true_of_mem fun o ho => goodLift_of_ok hm4 hOk hs ho]
      have h5 : (l.1.1.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hOk.2.1).ne'
      field_simp
  · rfl

/-! ### 4. Error families -/

/-- Error families with bounded labels: `ErrFamily.IsCorrection` without the condition on bad bonds. -/
structure ErrFamily.Bdd {M : PCMGroupRep} (R : ℕ) (Per : ℕ → Prop) (A cap : ℝ) (F : ErrFamily M) :
    Prop where
  bulk_shape : ∀ X s, F.bulk X s ≠ 0 → BulkShape R X s
  bulk_local : ∀ X s, DependsOnSites X (F.bulk X s)
  bulk_meas : ∀ X s, Measurable (F.bulk X s)
  bulk_spin : ∀ X s (u v : M.G) q, F.bulk X s (fun x => u * q x * v) = F.bulk X s q
  bulk_square : ∀ X s (g : Fin 8) q,
    F.bulk (X.image (squareSym g)) s q = F.bulk X s (fun x => q (squareSym g x))
  bulk_bound : ∃ N : Finset LatticeSite × ℕ → ℝ, (∀ l, 0 ≤ N l) ∧
    (∀ X s q, |F.bulk X s q| ≤ N (X, s)) ∧
    ∀ S : Finset (Finset LatticeSite × ℕ), ∑ l ∈ S, Real.exp (A * l.2) * N l ≤ cap
  wind_shape : ∀ n [NeZero n], Per n → ∀ o X s, F.wind n o X s ≠ 0 → WindShape R n o X s
  wind_local : ∀ n [NeZero n], Per n → ∀ o X s, DependsOnSites X (F.wind n o X s)
  wind_meas : ∀ n [NeZero n], Per n → ∀ o X s, Measurable (F.wind n o X s)
  wind_bound : ∀ n [NeZero n], Per n → ∀ o : TorusSite n,
    ∃ N : Finset (TorusSite n) × ℕ → ℝ, (∀ l, 0 ≤ N l) ∧ (∀ X s V, |F.wind n o X s V| ≤ N (X, s)) ∧
    ∀ S : Finset (Finset (TorusSite n) × ℕ), ∑ l ∈ S, Real.exp (A * l.2) * N l ≤ cap

lemma ErrFamily.IsCorrection.bdd {M : PCMGroupRep} {L : ℕ} {Cadm P H A cap : ℝ} {F : ErrFamily M}
    (h : F.IsCorrection L Cadm P H A cap) : F.Bdd (levelRad H) (LevelPeriod M L Cadm H) A cap :=
  ⟨h.bulk_shape, h.bulk_local, h.bulk_meas, h.bulk_spin, h.bulk_square, h.bulk_bound, h.wind_shape,
    h.wind_local, h.wind_meas, h.wind_bound⟩

/-- Winding part of an error family, summed over the anchors. -/
noncomputable def errWind {M : PCMGroupRep} (F : ErrFamily M) (m : ℕ) (l : TLab m) (V : TorusConfig M m) :
    ℝ :=
  if h : m = 0 then 0 else haveI : NeZero m := ⟨h⟩
    if l.1.2 = ∅ then ∑ o : TorusSite m, F.wind m o l.1.1 l.2 V else 0

lemma errWind_eq {M : PCMGroupRep} (F : ErrFamily M) (m : ℕ) [NeZero m] (l : TLab m)
    (V : TorusConfig M m) :
    errWind F m l V = if l.1.2 = ∅ then ∑ o : TorusSite m, F.wind m o l.1.1 l.2 V else 0 := by
  unfold errWind; rw [dite_eq_right (NeZero.ne m)]

/-- The activity pair of an error family. The inventories are empty. -/
noncomputable def errAct {M : PCMGroupRep} (R : ℕ) (F : ErrFamily M) : ActPair M :=
  anchoredAct R (fun l q => if l.1.2 = ∅ then F.bulk l.1.1 l.2 q else 0) (errWind F)

lemma err_bulk_ok {M : PCMGroupRep} {R : ℕ} {Per : ℕ → Prop} {A cap : ℝ} {F : ErrFamily M}
    (hF : F.Bdd R Per A cap) (l : LLab) (q : LatticeSite → M.G)
    (h : (if l.1.2 = ∅ then F.bulk l.1.1 l.2 q else 0) ≠ 0) :
    LLab.Ok R l ∧ ((0, 0) : LatticeSite) ∈ l.1.1 := by
  split_ifs at h with hD
  · obtain ⟨h1, h2, -, h4⟩ := hF.bulk_shape _ _ (fun h0 => h (by rw [h0]; rfl))
    exact ⟨⟨h1, ⟨_, h2⟩, fun e he => by rw [hD] at he; exact absurd he (Finset.notMem_empty e), h4⟩, h2⟩
  · exact absurd rfl h

lemma err_wind_ok {M : PCMGroupRep} {R : ℕ} {Per : ℕ → Prop} {A cap : ℝ} {F : ErrFamily M}
    (hF : F.Bdd R Per A cap) (m : ℕ) [NeZero m] (hm : Per m) (l : TLab m) (V : TorusConfig M m)
    (h : errWind F m l V ≠ 0) : TLab.Ok R l ∧ ¬IsShort m R l.2 := by
  rw [errWind_eq] at h
  split_ifs at h with hD
  · obtain ⟨o, -, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨h1, h2, h3, -, h5⟩ := hF.wind_shape m hm o _ _ (fun h0 => h1 (by rw [h0]; rfl))
    exact ⟨⟨h1, ⟨_, h3⟩, fun e he => by rw [hD] at he; exact absurd he (Finset.notMem_empty e), h5⟩, h2⟩
  · exact absurd rfl h

/-- The number of anchors on the torus is paid by one unit of exponent of a long load. -/
lemma anchors_le {m R s : ℕ} (hR : 1 ≤ R) (hs : ¬IsShort m R s) :
    ((m : ℝ)) ^ 2 * Real.exp (-(s : ℝ)) ≤ 32 * siteConst R := by
  unfold IsShort at hs
  have h1 : (m : ℝ) ≤ 64 * s * R := by exact_mod_cast not_lt.mp hs
  have h2 : (s : ℝ) ^ 2 * Real.exp (-(s : ℝ)) ≤ 2 := by
    have h3 := Real.quadratic_le_exp_of_nonneg (Nat.cast_nonneg s : (0 : ℝ) ≤ s)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h4 : (m : ℝ) ^ 2 ≤ (64 * s * R) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg m) h1 2
  calc (m : ℝ) ^ 2 * Real.exp (-(s : ℝ)) ≤ (64 * s * R) ^ 2 * Real.exp (-(s : ℝ)) :=
        mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = 4096 * (R : ℝ) ^ 2 * ((s : ℝ) ^ 2 * Real.exp (-(s : ℝ))) := by ring
    _ ≤ 4096 * (R : ℝ) ^ 2 * 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ 32 * siteConst R := by unfold siteConst; push_cast; nlinarith

/-- Shape of a letter of an error family at its anchor. -/
def ErrOk (R : ℕ) (l : LLab) : Prop := (LLab.Ok R l ∧ ((0, 0) : LatticeSite) ∈ l.1.1) ∧ l.1.2 = ∅

/-- Shape of a winding letter of an error family. -/
def WindOk {m : ℕ} (R : ℕ) (l : TLab m) : Prop := (TLab.Ok R l ∧ ¬IsShort m R l.2) ∧ l.1.2 = ∅

/-- A majorant of the bulk labels, restricted to labels of the right shape. -/
noncomputable def errMaj (R : ℕ) (N : Finset LatticeSite × ℕ → ℝ) (l : LLab) : ℝ :=
  if ErrOk R l then N (l.1.1, l.2) else 0

/-- A majorant of the winding labels, summed over the anchors. -/
noncomputable def windMaj {m : ℕ} [NeZero m] (R : ℕ) (N : TorusSite m → Finset (TorusSite m) × ℕ → ℝ)
    (l : TLab m) : ℝ := if WindOk R l then ∑ o, N o (l.1.1, l.2) else 0

lemma errMaj_nonneg {R : ℕ} {N : Finset LatticeSite × ℕ → ℝ} (hN : ∀ l, 0 ≤ N l) (l : LLab) :
    0 ≤ errMaj R N l := by unfold errMaj; split_ifs; exacts [hN _, le_rfl]

lemma windMaj_nonneg {m : ℕ} [NeZero m] {R : ℕ} {N : TorusSite m → Finset (TorusSite m) × ℕ → ℝ}
    (hN : ∀ o l, 0 ≤ N o l) (l : TLab m) : 0 ≤ windMaj R N l := by
  unfold windMaj; split_ifs; exacts [Finset.sum_nonneg fun o _ => hN o _, le_rfl]

lemma errMaj_ok {R : ℕ} {N : Finset LatticeSite × ℕ → ℝ} {l : LLab} (h : errMaj R N l ≠ 0) :
    ErrOk R l := by by_contra h1; exact h (ite_eq_right h1)

lemma windMaj_ok {m : ℕ} [NeZero m] {R : ℕ} {N : TorusSite m → Finset (TorusSite m) × ℕ → ℝ} {l : TLab m}
    (h : windMaj R N l ≠ 0) : WindOk R l := by by_contra h1; exact h (ite_eq_right h1)

lemma load_mul_exp_le {A A' : ℝ} (hA : A + 1 ≤ A') (s : ℕ) :
    (s : ℝ) * Real.exp (A * s) ≤ Real.exp (A' * s) := by
  have h1 : (s : ℝ) ≤ Real.exp s := by linarith [Real.add_one_le_exp (s : ℝ)]
  calc (s : ℝ) * Real.exp (A * s) ≤ Real.exp s * Real.exp (A * s) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp ((A + 1) * s) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (A' * s) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg s))

/-- Each bulk label is counted once per site. -/
lemma errMaj_anchorLe {R : ℕ} {A A' cap : ℝ} {N : Finset LatticeSite × ℕ → ℝ} (hA : A + 1 ≤ A')
    (hN0 : ∀ l, 0 ≤ N l)
    (hN2 : ∀ S : Finset (Finset LatticeSite × ℕ), ∑ l ∈ S, Real.exp (A' * l.2) * N l ≤ cap) :
    AnchorLe A (siteConst R * cap) (errMaj R N) := by
  have hK := one_le_siteConst R
  intro Λ
  have h1 : ∀ l ∈ Λ, (l.1.1.card : ℝ) * (Real.exp (A * l.2) * errMaj R N l) ≤
      if ErrOk R l then siteConst R * (Real.exp (A' * l.2) * N (l.1.1, l.2)) else 0 := by
    intro l _
    unfold errMaj
    split_ifs with hl
    · have h2 := hl.1.1.card_le
      calc (l.1.1.card : ℝ) * (Real.exp (A * l.2) * N (l.1.1, l.2))
          ≤ (siteConst R * l.2) * (Real.exp (A * l.2) * N (l.1.1, l.2)) :=
            mul_le_mul_of_nonneg_right h2 (mul_nonneg (Real.exp_pos _).le (hN0 _))
        _ = siteConst R * ((l.2 * Real.exp (A * l.2)) * N (l.1.1, l.2)) := by ring
        _ ≤ siteConst R * (Real.exp (A' * l.2) * N (l.1.1, l.2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            exact mul_le_mul_of_nonneg_right (load_mul_exp_le hA l.2) (hN0 _)
    · simp
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  rw [← Finset.sum_image (s := Λ.filter (ErrOk R)) (g := fun l : LLab => (l.1.1, l.2))
    (f := fun l => Real.exp (A' * l.2) * N l)]
  · exact hN2 _
  · intro l hl l' hl' h
    have h2 := (Finset.mem_filter.mp hl).2.2
    have h3 := (Finset.mem_filter.mp hl').2.2
    rw [Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext h.1 (h2.trans h3.symm)) h.2

/-- The number of anchors of a winding label is paid by its long load. -/
lemma windMaj_hit {m : ℕ} [NeZero m] {R : ℕ} (hR : 1 ≤ R) {A A' cap : ℝ} (hA : A + 1 ≤ A')
    {N : TorusSite m → Finset (TorusSite m) × ℕ → ℝ} (hN0 : ∀ o l, 0 ≤ N o l)
    (hN2 : ∀ o, ∀ S : Finset (Finset (TorusSite m) × ℕ), ∑ l ∈ S, Real.exp (A' * l.2) * N o l ≤ cap) :
    HitLe A (32 * siteConst R * cap) (windMaj R N) := by
  have hK := one_le_siteConst R
  intro x Λ
  have hm0 : (0 : ℝ) < (m : ℝ) ^ 2 := by
    have : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
    positivity
  have h1 : ∀ l ∈ Λ.filter (fun l => x ∈ l.1.1), Real.exp (A * l.2) * windMaj R N l ≤
      ∑ o : TorusSite m, if WindOk R l then (32 * siteConst R / (m : ℝ) ^ 2) *
        (Real.exp (A' * l.2) * N o (l.1.1, l.2)) else 0 := by
    intro l _
    unfold windMaj
    split_ifs with hl
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun o _ => ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (hN0 o _)
      have h2 := anchors_le hR hl.1.2
      have h3 : Real.exp (A * l.2) ≤ Real.exp (-(l.2 : ℝ)) * Real.exp (A' * l.2) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        nlinarith [(Nat.cast_nonneg l.2 : (0 : ℝ) ≤ l.2)]
      refine h3.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      rw [le_div_iff₀ hm0, mul_comm]; exact h2
    · simp
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_comm]
  have h2 : ∀ o : TorusSite m, ∑ l ∈ Λ.filter (fun l => x ∈ l.1.1), (if WindOk R l then
      (32 * siteConst R / (m : ℝ) ^ 2) * (Real.exp (A' * l.2) * N o (l.1.1, l.2)) else 0) ≤
      (32 * siteConst R / (m : ℝ) ^ 2) * cap := by
    intro o
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.sum_image (s := (Λ.filter fun l => x ∈ l.1.1).filter (WindOk R))
      (g := fun l : TLab m => (l.1.1, l.2)) (f := fun l => Real.exp (A' * l.2) * N o l)]
    · exact hN2 o _
    · intro l hl l' hl' h
      have h2 := (Finset.mem_filter.mp hl).2.2
      have h3 := (Finset.mem_filter.mp hl').2.2
      rw [Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext h.1 (h2.trans h3.symm)) h.2
  refine (Finset.sum_le_sum fun o _ => h2 o).trans (le_of_eq ?_)
  have hm1 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
  push_cast
  field_simp

theorem errAct_reg {M : PCMGroupRep} {R : ℕ} {Per : ℕ → Prop} {A A' cap : ℝ} {F : ErrFamily M}
    (hF : F.Bdd R Per A' cap) (hA : A + 1 ≤ A') (hcap : 0 ≤ cap) (hR : 1 ≤ R) :
    (errAct R F).Reg R Per A (siteConst R * cap + 32 * siteConst R * cap) := by
  have hK := one_le_siteConst R
  obtain ⟨N, hN0, hN1, hN2⟩ := hF.bulk_bound
  refine anchoredAct_reg (by positivity) (N := errMaj R N)
    ⟨err_bulk_ok hF, fun l q q' h => ?_, fun l => ?_, fun l u v q => ?_, fun l g q => ?_,
      errMaj_nonneg hN0, fun l h => (errMaj_ok h).1, fun l q => ?_, errMaj_anchorLe hA hN0 hN2⟩
    fun m _ hm => ?_
  · rw [hF.bulk_local l.1.1 l.2 q q' h]
  · split_ifs; exacts [hF.bulk_meas _ _, measurable_const]
  · rw [hF.bulk_spin]
  · have h1 := hF.bulk_square l.1.1 l.2 g q
    simp only [mapLabel, Finset.image_eq_empty, h1]
  · by_cases h : (if l.1.2 = ∅ then F.bulk l.1.1 l.2 q else 0) = 0
    · rw [h, abs_zero]; exact errMaj_nonneg hN0 l
    · have hD : l.1.2 = ∅ := by by_contra hD; exact h (ite_eq_right hD)
      unfold errMaj
      rw [ite_eq_left (show ErrOk R l from ⟨err_bulk_ok hF l q h, hD⟩), ite_eq_left hD]
      exact hN1 _ _ q
  · choose N' hN0' hN1' hN2' using hF.wind_bound m hm
    refine ⟨windMaj R N', err_wind_ok hF m hm, fun l V V' h => ?_, fun l => ?_, windMaj_nonneg hN0',
      fun l h => (windMaj_ok h).1, fun l V => ?_, windMaj_hit hR hA hN0' hN2'⟩
    · rw [errWind_eq, errWind_eq]
      simp only [fun o => hF.wind_local m hm o l.1.1 l.2 V V' h]
    · have h1 : errWind F m l = fun V => if l.1.2 = ∅ then ∑ o : TorusSite m, F.wind m o l.1.1 l.2 V
          else 0 := funext fun V => errWind_eq F m l V
      rw [h1]
      split_ifs
      · exact Finset.measurable_fun_sum _ fun o _ => hF.wind_meas m hm o _ _
      · exact measurable_const
    · by_cases h : errWind F m l V = 0
      · rw [h, abs_zero]; exact windMaj_nonneg hN0' l
      · have h1 := err_wind_ok hF m hm l V h
        rw [errWind_eq] at h ⊢
        have hD : l.1.2 = ∅ := by by_contra hD; exact h (ite_eq_right hD)
        unfold windMaj
        rw [ite_eq_left hD, ite_eq_left (show WindOk R l from ⟨h1, hD⟩)]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun o _ => hN1' o _ _ V)

/-- The labels of an error family have empty inventories. -/
lemma errAct_letter {M : PCMGroupRep} (R : ℕ) (F : ErrFamily M) :
    (∀ l q, (errAct R F).lat l q ≠ 0 → l.1.2 = ∅) ∧
      ∀ m [NeZero m] l V, (errAct R F).tor m l V ≠ 0 → l.1.2 = ∅ := by
  constructor
  · intro l q h
    obtain ⟨a, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    by_contra h2
    exact h1 (ite_eq_right (fun h3 => h2 (Finset.image_eq_empty.mp h3)))
  · intro m _ l V h
    simp only [errAct, anchoredAct] at h
    split_ifs at h with hs
    · obtain ⟨o, ho, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have hg := (Finset.mem_filter.mp ho).2
      have h2 : (liftLabel o l).1.2 = ∅ := by
        by_contra h2; exact h1 (ite_eq_right h2)
      have h3 : (torLabel o (liftLabel o l)).1.2 = l.1.2 := by rw [hg]
      rw [← h3]; exact Finset.image_eq_empty.mpr h2
    · rw [errWind_eq] at h
      by_contra h2; exact h (ite_eq_right h2)

lemma ErrFamily.Bdd.summable_wind {M : PCMGroupRep} {R : ℕ} {Per : ℕ → Prop} {A cap : ℝ}
    {F : ErrFamily M} (hF : F.Bdd R Per A cap) (hA : 0 ≤ A) {m : ℕ} [NeZero m] (hm : Per m)
    (o : TorusSite m) (V : TorusConfig M m) :
    Summable fun l : Finset (TorusSite m) × ℕ => F.wind m o l.1 l.2 V := by
  obtain ⟨N, h1, h2, h3⟩ := hF.wind_bound m hm o
  refine Summable.of_norm_bounded (g := N) ?_ fun l => h2 _ _ V
  refine summable_of_sum_le (c := cap) h1 fun u => (Finset.sum_le_sum fun l _ => ?_).trans (h3 u)
  exact le_mul_of_one_le_left (h1 _) (Real.one_le_exp (by positivity))

/-- The weight of a support is the sum over loads of the torus activities. -/
theorem setWeight_eq {M : PCMGroupRep} {R : ℕ} {Per : ℕ → Prop} {A cap : ℝ} {F : ErrFamily M}
    (hF : F.Bdd R Per A cap) (hA : 0 ≤ A) (hR : 1 ≤ R) (m : ℕ) [NeZero m] (hm : Per m)
    (V : TorusConfig M m) (X : Finset (TorusSite m)) :
    F.setWeight R m V X = ∑' s : ℕ, (errAct R F).tor m ((X, ∅), s) V := by
  have hsum : ∀ o : TorusSite m, Summable fun s : ℕ => F.wind m o X s V := fun o =>
    (hF.summable_wind hA hm o V).comp_injective (i := fun s : ℕ => (X, s))
      fun s s' h => (Prod.mk.inj h).2
  have hW : ∀ s : ℕ, errWind F m ((X, ∅), s) V = ∑ o : TorusSite m, F.wind m o X s V := fun s => by
    rw [errWind_eq, ite_eq_left rfl]
  have h1 := anchoredAct_tsum hR (err_bulk_ok hF) (fun l V h => (err_wind_ok hF m hm l V h).2) V X ∅
    (by simp only [hW]; exact summable_sum fun o _ => hsum o)
  unfold errAct
  rw [h1]
  simp only [hW]
  rw [Summable.tsum_finsetSum fun o _ => hsum o, ← Finset.sum_add_distrib]
  unfold ErrFamily.setWeight
  refine Finset.sum_congr rfl fun o _ => ?_
  congr 1
  have hinj : Function.Injective fun l : Finset LatticeSite × ℕ =>
      (((l.1, (∅ : Finset LatticeBond)), l.2) : LLab) := fun l l' h => by
    simp only [Prod.mk.injEq, and_true] at h
    exact Prod.ext h.1 h.2
  rw [← hinj.tsum_eq]
  · refine tsum_congr fun l => ?_
    by_cases hc : IsShort m R l.2 ∧ l.1.image (fun x => o + projTorus m x) = X
    · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, hc.2, Finset.image_empty _⟩, ite_eq_left rfl]
    · rw [ite_eq_right hc, ite_eq_right fun h => hc ⟨h.1, h.2.1⟩]
  · intro l hl
    have h2 : l.1.2 = ∅ := by
      by_contra h2
      refine hl ?_
      dsimp only
      rw [ite_eq_right h2, ite_self]
    exact ⟨(l.1.1, l.2), Prod.ext (Prod.ext rfl h2.symm) rfl⟩

/-- The bare sum of an error family is the sum of the weights of all supports. -/
theorem bareSum_eq {M : PCMGroupRep} {R : ℕ} {Per : ℕ → Prop} {A cap : ℝ} {F : ErrFamily M}
    (hF : F.Bdd R Per A cap) (hA : 0 ≤ A) (hR : 1 ≤ R) (m : ℕ) [NeZero m] (hm : Per m)
    (V : TorusConfig M m) :
    F.bareSum R m V = ∑ X : Finset (TorusSite m), ∑' s : ℕ, (errAct R F).tor m ((X, ∅), s) V := by
  rw [Finset.sum_congr rfl fun X _ => (setWeight_eq hF hA hR m hm V X).symm]
  unfold ErrFamily.bareSum ErrFamily.setWeight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.sum_add_distrib]
  congr 1
  · -- short bulk labels: finitely many are nonzero
    let T : Finset (Finset LatticeSite × ℕ) := (latticeBall (m / 4)).powerset ×ˢ Finset.range m
    have hT : ∀ l : Finset LatticeSite × ℕ, l ∉ T → IsShort m R l.2 → F.bulk l.1 l.2 (anchoredCfg V o) = 0 := by
      intro l hl hs
      by_contra h
      obtain ⟨-, h2, -, h4⟩ := hF.bulk_shape _ _ (fun h0 => h (by rw [h0]; rfl))
      refine hl (Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr fun x hx => ?_,
        Finset.mem_range.mpr (hs.lt hR)⟩)
      rw [mem_latticeBall_div]
      exact latSmall_of_record hs h4 x hx _ h2
    have h1 : ∀ X : Finset (TorusSite m), ∑' l : Finset LatticeSite × ℕ, (if IsShort m R l.2 ∧
        l.1.image (fun x => o + projTorus m x) = X then F.bulk l.1 l.2 (anchoredCfg V o) else 0) =
        ∑ l ∈ T, if IsShort m R l.2 ∧ l.1.image (fun x => o + projTorus m x) = X then
          F.bulk l.1 l.2 (anchoredCfg V o) else 0 := fun X => tsum_eq_sum fun l hl => by
      split_ifs with hc
      · exact hT l hl hc.1
      · rfl
    rw [Finset.sum_congr rfl fun X _ => h1 X, Finset.sum_comm, tsum_eq_sum (s := T)]
    · refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hs : IsShort m R l.2
      · simp only [hs, true_and, ite_true]
        rw [Finset.sum_ite_eq Finset.univ, ite_eq_left (Finset.mem_univ _)]
      · simp [hs]
    · intro l hl
      split_ifs with hs
      · exact hT l hl hs
      · rfl
  · rw [(hF.summable_wind hA hm o V).tsum_prod, tsum_fintype]

end PCMMassGap
