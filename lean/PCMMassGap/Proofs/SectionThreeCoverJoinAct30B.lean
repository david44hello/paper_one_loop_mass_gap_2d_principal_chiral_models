-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeCoverAct30B
import Mathlib

/-!
# Section 3, the cover: joined activity pairs

`joinAct G E` joins the letters `exp(-E) - 1` to the cover labels `G`. It is regular with norm at most
`2 w` if `G` has norm `w` (`joinAct_reg`), and it turns a cover sum of `G` times `exp(-E)` over the labels of
`E` that meet the cover into a cover sum (`joinAct_identity`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Topology
open Classical MeasureTheory Filter

/-! ### 1. Growing a connected set of labels -/

/-- A property of sets of labels that survives adding a neighbor holds for every connected set. -/
lemma connected_induction {ι σ : Type*} [DecidableEq ι] [DecidableEq σ] {supp : ι → Finset σ}
    {C : Finset ι} (hconn : IsSuppConnected supp C) (P : Finset ι → Prop) {i₀ : ι} (hi₀ : i₀ ∈ C)
    (h1 : P {i₀}) (hstep : ∀ C' ⊆ C, P C' → ∀ l ∈ C, l ∉ C' →
      (∃ l' ∈ C', ¬Disjoint (supp l') (supp l)) → P (insert l C')) : P C := by
  let F : Finset (Finset ι) := C.powerset.filter fun C' => i₀ ∈ C' ∧ P C'
  have hF : F.Nonempty := ⟨{i₀}, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hi₀), Finset.mem_singleton_self _, h1⟩⟩
  obtain ⟨C', hC', hmax⟩ := Finset.exists_max_image F Finset.card hF
  obtain ⟨h2, h3, h4⟩ := Finset.mem_filter.mp hC'
  have h2 := Finset.mem_powerset.mp h2
  by_cases h5 : C' = C
  · exact h5 ▸ h4
  exfalso
  obtain ⟨i, hi, hi'⟩ : ∃ i ∈ C, i ∉ C' := by
    by_contra h
    push Not at h
    exact h5 (Finset.Subset.antisymm h2 h)
  have hcross : ∀ j, InSetReach supp C i₀ j → j ∉ C' →
      ∃ a ∈ C', ∃ b ∈ C, b ∉ C' ∧ ¬Disjoint (supp a) (supp b) := by
    intro j hj
    induction hj with
    | refl => exact fun h => absurd h3 h
    | @tail a b _ hab ih =>
      intro hb
      by_cases ha : a ∈ C'
      · exact ⟨a, ha, b, hab.2.1, hb, hab.2.2⟩
      · exact ih ha
  obtain ⟨a, ha, b, hb, hb', hab⟩ := hcross i (hconn i₀ hi₀ i hi) hi'
  have h6 : insert b C' ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (Finset.insert_subset hb h2), Finset.mem_insert_of_mem h3, hstep C' h2 h4 b hb hb' ⟨a, ha, hab⟩⟩
  have h7 := hmax _ h6
  rw [Finset.card_insert_of_notMem hb'] at h7
  omega

section Union

variable {Site Bond : Type*} [DecidableEq Site] [DecidableEq Bond]

lemma unionSupp_insert (l : CLabel Site Bond) (C : Finset (CLabel Site Bond)) :
    unionSupp (insert l C) = l.1.1 ∪ unionSupp C := Finset.biUnion_insert

/-- A record function of supports that is additive on meeting supports is additive on connected sets. -/
lemma record_of_connected (Rec : Finset Site → ℕ → Prop)
    (hu : ∀ X Y s s', Rec X s → Rec Y s' → ∀ p, p ∈ X → p ∈ Y → Rec (X ∪ Y) (s + s'))
    {C : Finset (CLabel Site Bond)} (hne : C.Nonempty)
    (hconn : IsSuppConnected (fun l : CLabel Site Bond => l.1.1) C) (hC : ∀ l ∈ C, Rec l.1.1 l.2) :
    Rec (unionSupp C) (sumLoad C) := by
  obtain ⟨i₀, hi₀⟩ := hne
  refine connected_induction hconn (fun C' => Rec (unionSupp C') (sumLoad C')) hi₀ ?_ ?_
  · simpa [unionSupp, sumLoad] using hC i₀ hi₀
  · intro C' _ h1 l hl hl' h2
    obtain ⟨l', hl1, hl2⟩ := h2
    obtain ⟨p, hp, hp'⟩ := Finset.not_disjoint_iff.mp hl2
    rw [unionSupp_insert, sumLoad, Finset.sum_insert hl']
    exact hu _ _ _ _ (hC l hl) h1 p hp' (Finset.mem_biUnion.mpr ⟨l', hl1, hp⟩)

end Union

lemma latOk_union {R : ℕ} {C : Finset LLab} (hJ : Joined C) (hC : ∀ l ∈ C, LLab.Ok R l) :
    LLab.Ok R ((unionSupp C, unionInv C), sumLoad C) := by
  obtain ⟨l, hl⟩ := hJ.ne
  refine ⟨(hC l hl).1.trans (Finset.single_le_sum (f := fun l : LLab => l.2)
    (fun _ _ => Nat.zero_le _) hl), ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := (hC l hl).2.1
    exact ⟨x, Finset.mem_biUnion.mpr ⟨l, hl, hx⟩⟩
  · intro e he
    obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp he
    obtain ⟨h1, h2⟩ := (hC i hi).2.2.1 e hei
    exact ⟨Finset.mem_biUnion.mpr ⟨i, hi, h1⟩, Finset.mem_biUnion.mpr ⟨i, hi, h2⟩⟩
  · exact record_of_connected (LatRecord R) (fun X Y s s' hX hY p h1 h2 => hX.union hY h1 h2)
      hJ.ne hJ.conn fun l hl => (hC l hl).2.2.2

lemma torOk_union {m R : ℕ} [NeZero m] {C : Finset (TLab m)} (hJ : Joined C)
    (hC : ∀ l ∈ C, TLab.Ok R l) : TLab.Ok R ((unionSupp C, unionInv C), sumLoad C) := by
  obtain ⟨l, hl⟩ := hJ.ne
  refine ⟨(hC l hl).1.trans (Finset.single_le_sum (f := fun l : TLab m => l.2)
    (fun _ _ => Nat.zero_le _) hl), ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := (hC l hl).2.1
    exact ⟨x, Finset.mem_biUnion.mpr ⟨l, hl, hx⟩⟩
  · intro e he
    obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp he
    obtain ⟨h1, h2⟩ := (hC i hi).2.2.1 e hei
    exact ⟨Finset.mem_biUnion.mpr ⟨i, hi, h1⟩, Finset.mem_biUnion.mpr ⟨i, hi, h2⟩⟩
  · exact record_of_connected (TorusRecord m R) (fun X Y s s' hX hY p h1 h2 => hX.union hY h1 h2)
      hJ.ne hJ.conn fun l hl => (hC l hl).2.2.2

/-! ### 2. Joined weights with cover labels and letters -/

/-- Weight of a label: `g` for a cover label, `exp(-e) - 1` for a letter. -/
noncomputable def mixW {Site Bond : Type*} (g e : CLabel Site Bond → ℝ) (l : CLabel Site Bond) : ℝ :=
  if l.1.2.Nonempty then g l else Real.exp (-e l) - 1

/-- Majorant of the weight of a label. -/
noncomputable def mixN {Site Bond : Type*} (Ng Ne : CLabel Site Bond → ℝ) (l : CLabel Site Bond) : ℝ :=
  if l.1.2.Nonempty then Ng l else 2 * Ne l

lemma mixW_ne_zero {Site Bond : Type*} {g e : CLabel Site Bond → ℝ} {l : CLabel Site Bond}
    (h : mixW g e l ≠ 0) : g l ≠ 0 ∧ l.1.2.Nonempty ∨ e l ≠ 0 ∧ ¬l.1.2.Nonempty := by
  unfold mixW at h
  split_ifs at h with hD
  · exact Or.inl ⟨h, hD⟩
  · exact Or.inr ⟨fun h0 => h (by rw [h0]; simp), hD⟩

lemma mixN_ne_zero {Site Bond : Type*} {g e : CLabel Site Bond → ℝ} {l : CLabel Site Bond}
    (h : mixN g e l ≠ 0) : g l ≠ 0 ∨ e l ≠ 0 := by
  unfold mixN at h
  split_ifs at h with hD
  · exact Or.inl h
  · exact Or.inr fun h0 => h (by rw [h0]; simp)

lemma abs_mixW_le {Site Bond : Type*} {g e Ng Ne : CLabel Site Bond → ℝ} (hg : ∀ l, |g l| ≤ Ng l)
    (he : ∀ l, |e l| ≤ Ne l) (hNe : ∀ l, Ne l ≤ 1) (l : CLabel Site Bond) :
    |mixW g e l| ≤ mixN Ng Ne l := by
  unfold mixW mixN
  split_ifs with hD
  · exact hg l
  · have h1 := Real.abs_exp_sub_one_le (x := -e l) (by rw [abs_neg]; exact (he l).trans (hNe l))
    rw [abs_neg] at h1
    linarith [he l]

lemma exists_label_of_joinW_ne_zero {Site Bond : Type*} [DecidableEq Site] [DecidableEq Bond]
    {W : CLabel Site Bond → ℝ} {S : Finset Site} {D : Finset Bond} {s : ℕ} (h : joinW W S D s ≠ 0) :
    ∃ C : Finset (CLabel Site Bond), Joined C ∧ unionSupp C = S ∧ unionInv C = D ∧ sumLoad C = s ∧
      ∀ l ∈ C, W l ≠ 0 := by
  obtain ⟨C, hC, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨-, hJ, h2, h3⟩ := Finset.mem_filter.mp hC
  rw [Prod.mk.injEq] at h2
  exact ⟨C, hJ, h2.1, h2.2, h3, Finset.prod_ne_zero_iff.mp h1⟩

lemma joinW_congr {Site Bond : Type*} [DecidableEq Site] [DecidableEq Bond]
    {W W' : CLabel Site Bond → ℝ} {S : Finset Site} {D : Finset Bond} {s : ℕ}
    (h : ∀ l : CLabel Site Bond, l.1.1 ⊆ S → l.2 ≤ s → W l = W' l) : joinW W S D s = joinW W' S D s := by
  refine Finset.sum_congr rfl fun C hC => Finset.prod_congr rfl fun l hl => ?_
  have h1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1 hl
  obtain ⟨h2, h3⟩ := Finset.mem_product.mp h1
  exact h l (Finset.mem_powerset.mp (Finset.mem_product.mp h2).1)
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp h3))

lemma measurable_joinW {Site Bond Ω : Type*} [DecidableEq Site] [DecidableEq Bond] [MeasurableSpace Ω]
    {W : Ω → CLabel Site Bond → ℝ} (h : ∀ l, Measurable fun ω => W ω l) (S : Finset Site)
    (D : Finset Bond) (s : ℕ) : Measurable fun ω => joinW (W ω) S D s :=
  Finset.measurable_fun_sum _ fun _ _ => Finset.measurable_fun_prod _ fun l _ => h l

/-- A nonempty label is bounded by the hit norm. -/
lemma HitLe.single {Site Bond : Type*} [DecidableEq Site] {A w : ℝ} {N : CLabel Site Bond → ℝ}
    (h : HitLe A w N) (hA : 0 ≤ A) (hN : ∀ l, 0 ≤ N l) {l : CLabel Site Bond} (hl : l.1.1.Nonempty) :
    N l ≤ w := by
  obtain ⟨x, hx⟩ := hl
  have h1 := h x {l}
  rw [Finset.filter_singleton, ite_eq_left hx, Finset.sum_singleton] at h1
  have h2 : 1 ≤ Real.exp (A * l.2) := Real.one_le_exp (by positivity)
  nlinarith [hN l]

lemma HitLe.summable {Site Bond : Type*} [DecidableEq Site] {A w : ℝ} {N : CLabel Site Bond → ℝ}
    (h : HitLe A w N) (hA : 0 ≤ A) (hN : ∀ l, 0 ≤ N l) (hne : ∀ l, N l ≠ 0 → l.1.1.Nonempty)
    (γ : Finset Site × Finset Bond) : Summable fun s : ℕ => N (γ, s) := by
  by_cases hγ : γ.1.Nonempty
  · obtain ⟨x, hx⟩ := hγ
    refine summable_of_sum_le (c := w) (fun s => hN _) fun u => ?_
    have h1 := h x (u.image fun s => (γ, s))
    rw [Finset.filter_true_of_mem (fun l hl => by
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hl; exact hx),
      Finset.sum_image (fun s _ s' _ h => (Prod.mk.inj h).2)] at h1
    refine (Finset.sum_le_sum fun s _ => ?_).trans h1
    have h2 : 1 ≤ Real.exp (A * ((s : ℕ) : ℝ)) := Real.one_le_exp (by positivity)
    exact le_mul_of_one_le_left (hN _) h2
  · have h1 : (fun s : ℕ => N (γ, s)) = fun _ => 0 := by
      funext s; by_contra h2; exact hγ (hne _ h2)
    rw [h1]; exact summable_zero

/-! ### 3. The identity with all loads -/

/-- **Join identity with infinitely many loads.** -/
theorem join_identity_tsum {Site Bond : Type*} [DecidableEq Site] [DecidableEq Bond] [Fintype Site]
    [Fintype Bond] {g e : CLabel Site Bond → ℝ} (hg0 : ∀ l, g l ≠ 0 → l.1.1.Nonempty)
    (he0 : ∀ l, e l ≠ 0 → l.1.1.Nonempty)
    (hinv : ∀ l l', g l ≠ 0 → g l' ≠ 0 → Disjoint l.1.1 l'.1.1 → Disjoint l.1.2 l'.1.2)
    (hgs : ∀ γ, Summable fun s : ℕ => g (γ, s)) (hes : ∀ γ, Summable fun s : ℕ => e (γ, s))
    {N : CLabel Site Bond → ℝ} (hN : ∀ l, |mixW g e l| ≤ N l)
    (hNs : ∀ S D, Summable fun s : ℕ => joinW N S D s) (Bad : Finset Bond) :
    ∑ Γ ∈ (Finset.univ : Finset (Finset Site × Finset Bond)).powerset.filter (IsCoverFamily Bad),
      (∏ γ ∈ Γ, ∑' s : ℕ, g (γ, s)) *
        Real.exp (-∑ X ∈ (Finset.univ : Finset (Finset Site)).filter
          (fun X => ¬Disjoint X (Γ.biUnion Prod.fst)), ∑' s : ℕ, e ((X, ∅), s)) =
      mandatorySum (fun S D => ∑' s : ℕ, joinW (mixW g e) S D s) Bad := by
  -- truncated weights
  let W : ℕ → CLabel Site Bond → ℝ := fun n l => if l.2 < n then mixW g e l else 0
  let U : ℕ → Finset (CLabel Site Bond) := fun n => Finset.univ ×ˢ Finset.range n
  have hNnn : ∀ l, 0 ≤ N l := fun l => (abs_nonneg _).trans (hN l)
  have hWne : ∀ n l, W n l ≠ 0 → l.2 < n ∧ mixW g e l ≠ 0 := by
    intro n l h
    simp only [W] at h
    split_ifs at h with h1
    · exact ⟨h1, h⟩
    · exact absurd rfl h
  have hWabs : ∀ n l, |W n l| ≤ N l := by
    intro n l; simp only [W]; split_ifs
    · exact hN l
    · rw [abs_zero]; exact hNnn l
  have hid := fun n => join_identity (W n)
    (fun l h => by
      rcases mixW_ne_zero (hWne n l h).2 with h1 | h1
      · exact hg0 l h1.1
      · exact he0 l h1.1)
    (fun l l' h h' hd => by
      rcases mixW_ne_zero (hWne n l h).2 with h1 | h1
      · rcases mixW_ne_zero (hWne n l' h').2 with h2 | h2
        · exact hinv l l' h1.1 h2.1 hd
        · rw [Finset.not_nonempty_iff_eq_empty.mp h2.2]; exact Finset.disjoint_empty_right _
      · rw [Finset.not_nonempty_iff_eq_empty.mp h1.2]; exact Finset.disjoint_empty_left _)
    (U n) (fun l h => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (hWne n l h).1⟩)
    (sumLoad (U n) + 1) (Nat.lt_succ_self _) Bad
  -- the left side of the truncated identity
  have hleft : ∀ n, ∀ Γ ∈ (Finset.univ : Finset (Finset Site × Finset Bond)).powerset.filter
      (IsCoverFamily Bad), (∏ γ ∈ Γ, ∑ l ∈ (U n).filter (fun l => l.1 = γ), W n l) *
        ∏ l ∈ (U n).filter (fun l => l.1.2 = ∅ ∧ ¬Disjoint l.1.1 (Γ.biUnion Prod.fst)), (1 + W n l) =
      (∏ γ ∈ Γ, ∑ s ∈ Finset.range n, g (γ, s)) *
        Real.exp (-∑ X ∈ (Finset.univ : Finset (Finset Site)).filter
          (fun X => ¬Disjoint X (Γ.biUnion Prod.fst)), ∑ s ∈ Finset.range n, e ((X, ∅), s)) := by
    intro n Γ hΓ
    congr 1
    · refine Finset.prod_congr rfl fun γ hγ => ?_
      have hD := ((Finset.mem_filter.mp hΓ).2.1 γ hγ).2
      refine (Finset.sum_bij (fun s _ => (γ, s)) (fun s hs => ?_) (fun s _ s' _ h => (Prod.mk.inj h).2)
        (fun l hl => ?_) (fun s hs => ?_)).symm
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hl
        exact ⟨l.2, (Finset.mem_product.mp h1).2, Prod.ext h2.symm rfl⟩
      · simp only [W, mixW]
        rw [ite_eq_left (Finset.mem_range.mp hs), ite_eq_left hD]
    · rw [← Finset.sum_neg_distrib, Real.exp_sum]
      have h1 : ∀ X ∈ (Finset.univ : Finset (Finset Site)).filter
          (fun X => ¬Disjoint X (Γ.biUnion Prod.fst)),
          Real.exp (-∑ s ∈ Finset.range n, e ((X, ∅), s)) =
            ∏ s ∈ Finset.range n, (1 + W n ((X, ∅), s)) := by
        intro X _
        rw [← Finset.sum_neg_distrib, Real.exp_sum]
        refine Finset.prod_congr rfl fun s hs => ?_
        simp only [W, mixW]
        rw [ite_eq_left (Finset.mem_range.mp hs), ite_eq_right Finset.not_nonempty_empty]
        ring
      rw [Finset.prod_congr rfl h1, ← Finset.prod_product']
      refine (Finset.prod_bij (fun p _ => ((p.1, ∅), p.2)) (fun p hp => ?_) (fun p _ p' _ h => ?_)
        (fun l hl => ?_) (fun p _ => rfl)).symm
      · obtain ⟨h2, h3⟩ := Finset.mem_product.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, h3⟩, rfl,
          (Finset.mem_filter.mp h2).2⟩
      · simp only [Prod.mk.injEq, and_true] at h
        exact Prod.ext h.1 h.2
      · obtain ⟨h2, h3, h4⟩ := Finset.mem_filter.mp hl
        exact ⟨(l.1.1, l.2), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩,
          (Finset.mem_product.mp h2).2⟩, Prod.ext (Prod.ext rfl h3.symm) rfl⟩
  -- the right side of the truncated identity
  have hright : ∀ n S D, ∑ s ∈ Finset.range (sumLoad (U n) + 1), joinW (W n) S D s =
      ∑' s : ℕ, joinW (W n) S D s := by
    intro n S D
    refine (tsum_eq_sum fun s hs => ?_).symm
    by_contra h
    obtain ⟨C, -, -, -, h3, h4⟩ := exists_label_of_joinW_ne_zero h
    refine hs (Finset.mem_range.mpr (Nat.lt_succ_of_le ?_))
    rw [← h3]
    exact Finset.sum_le_sum_of_subset fun l hl => Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_range.mpr (hWne n l (h4 l hl)).1⟩
  have hR : Tendsto (fun n => mandatorySum
      (fun S D => ∑ s ∈ Finset.range (sumLoad (U n) + 1), joinW (W n) S D s) Bad) atTop
      (𝓝 (mandatorySum (fun S D => ∑' s : ℕ, joinW (mixW g e) S D s) Bad)) := by
    unfold mandatorySum
    refine tendsto_finsetSum _ fun Γ _ => tendsto_finsetProd _ fun γ _ => ?_
    simp only [hright]
    refine tendsto_tsum_of_dominated_convergence (hNs γ.1 γ.2) (fun s => ?_)
      (Eventually.of_forall fun n s => ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop s] with n hn
      refine joinW_congr fun l _ hl => ?_
      simp only [W]; rw [ite_eq_left (by omega)]
    · exact abs_joinW_le (hWabs n) _ _ _
  have hL : Tendsto (fun n => ∑ Γ ∈ (Finset.univ : Finset (Finset Site × Finset Bond)).powerset.filter
        (IsCoverFamily Bad), (∏ γ ∈ Γ, ∑ l ∈ (U n).filter (fun l => l.1 = γ), W n l) *
        ∏ l ∈ (U n).filter (fun l => l.1.2 = ∅ ∧ ¬Disjoint l.1.1 (Γ.biUnion Prod.fst)), (1 + W n l))
      atTop (𝓝 (∑ Γ ∈ (Finset.univ : Finset (Finset Site × Finset Bond)).powerset.filter
        (IsCoverFamily Bad), (∏ γ ∈ Γ, ∑' s : ℕ, g (γ, s)) *
        Real.exp (-∑ X ∈ (Finset.univ : Finset (Finset Site)).filter
          (fun X => ¬Disjoint X (Γ.biUnion Prod.fst)), ∑' s : ℕ, e ((X, ∅), s)))) := by
    refine tendsto_finsetSum _ fun Γ hΓ => ?_
    simp only [fun n => hleft n Γ hΓ]
    refine (tendsto_finsetProd _ fun γ _ => (hgs γ).hasSum.tendsto_sum_nat).mul ?_
    refine (Real.continuous_exp.tendsto _).comp (Tendsto.neg ?_)
    exact tendsto_finsetSum _ fun X _ => (hes (X, ∅)).hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique hL (hR.congr fun n => (hid n).symm)

/-! ### 4. The joined pair -/

/-- The letters `exp(-E) - 1` joined to the cover labels `G`. -/
noncomputable def joinAct {M : PCMGroupRep} (G E : ActPair M) : ActPair M where
  lat l q := joinW (mixW (fun i => G.lat i q) (fun i => E.lat i q)) l.1.1 l.1.2 l.2
  tor m l V := joinW (mixW (fun i => G.tor m i V) (fun i => E.tor m i V)) l.1.1 l.1.2 l.2

/-- The norm of the joined majorants. -/
lemma mixN_hit {Site Bond : Type*} [DecidableEq Site] [DecidableEq Bond] {A K w η : ℝ}
    (hK : 1 ≤ K) (hw : 0 ≤ w) (hwK : 8 * K * w ≤ 1) (hηK : 8 * K * η ≤ 1)
    {Ng Ne : CLabel Site Bond → ℝ} (hNg : ∀ l, 0 ≤ Ng l) (hNe : ∀ l, 0 ≤ Ne l)
    (hcg : ∀ l, Ng l ≠ 0 → ((l.1.1).card : ℝ) ≤ K * l.2)
    (hce : ∀ l, Ne l ≠ 0 → ((l.1.1).card : ℝ) ≤ K * l.2)
    (hg : HitLe (A + 1) w Ng) (he : HitLe (A + 1) η Ne) :
    HitLe A (2 * w) fun l => joinW (mixN Ng Ne) l.1.1 l.1.2 l.2 := by
  intro x Λ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ : ℝ := min (ε / 2) (1 / (8 * K))
  have hδ : 0 < δ := lt_min (by linarith) (by positivity)
  have hδK : 8 * K * δ ≤ 1 := by
    have h1 : δ ≤ 1 / (8 * K) := min_le_right _ _
    calc 8 * K * δ ≤ 8 * K * (1 / (8 * K)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 := by field_simp
  have hnn : ∀ l, 0 ≤ mixN Ng Ne l := fun l => by
    unfold mixN; split_ifs
    · exact hNg l
    · linarith [hNe l]
  have hsub : ∀ (N : CLabel Site Bond → ℝ) (y : Site) (Λ Λ' : Finset (CLabel Site Bond)),
      (∀ l, 0 ≤ N l) → (∀ l ∈ Λ', l ∈ Λ ∧ y ∈ l.1.1) →
      ∑ l ∈ Λ', Real.exp ((A + 1) * l.2) * N l ≤
        ∑ l ∈ Λ.filter (fun l => y ∈ l.1.1), Real.exp ((A + 1) * l.2) * N l :=
    fun N y Λ Λ' hN h => Finset.sum_le_sum_of_subset_of_nonneg
      (fun l hl => Finset.mem_filter.mpr (h l hl)) fun l _ _ => mul_nonneg (Real.exp_pos _).le (hN l)
  have h1 := joinW_hit_le (A := A) (K := K) (w := w + δ) (η := max (2 * η) (w + δ)) (by linarith)
    (by linarith) (le_max_right _ _) ?_ (mixN Ng Ne) hnn (fun l hl => ?_) (fun y Λ => ?_)
    (fun y Λ => ?_) x Λ
  · refine h1.trans ?_
    have h2 : δ ≤ ε / 2 := min_le_left _ _
    linarith
  · rcases max_cases (2 * η) (w + δ) with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h2] <;> nlinarith
  · rcases mixN_ne_zero hl with h2 | h2
    · exact hcg l h2
    · exact hce l h2
  · have h2 : ∑ l ∈ Λ.filter (fun l => y ∈ l.1.1 ∧ l.1.2.Nonempty),
        Real.exp ((A + 1) * l.2) * mixN Ng Ne l =
        ∑ l ∈ Λ.filter (fun l => y ∈ l.1.1 ∧ l.1.2.Nonempty), Real.exp ((A + 1) * l.2) * Ng l := by
      refine Finset.sum_congr rfl fun l hl => ?_
      unfold mixN; rw [ite_eq_left (Finset.mem_filter.mp hl).2.2]
    rw [h2]
    have h3 := hsub Ng y Λ _ hNg fun l (hl : l ∈ Λ.filter fun l => y ∈ l.1.1 ∧ l.1.2.Nonempty) =>
      ⟨(Finset.mem_filter.mp hl).1, (Finset.mem_filter.mp hl).2.1⟩
    linarith [hg y Λ]
  · have h2 : ∑ l ∈ Λ.filter (fun l => y ∈ l.1.1 ∧ ¬l.1.2.Nonempty),
        Real.exp ((A + 1) * l.2) * mixN Ng Ne l =
        2 * ∑ l ∈ Λ.filter (fun l => y ∈ l.1.1 ∧ ¬l.1.2.Nonempty),
          Real.exp ((A + 1) * l.2) * Ne l := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      unfold mixN; rw [ite_eq_right (Finset.mem_filter.mp hl).2.2]; ring
    rw [h2]
    refine le_trans ?_ (le_max_left _ _)
    have h3 := hsub Ne y Λ _ hNe fun l (hl : l ∈ Λ.filter fun l => y ∈ l.1.1 ∧ ¬l.1.2.Nonempty) =>
      ⟨(Finset.mem_filter.mp hl).1, (Finset.mem_filter.mp hl).2.1⟩
    linarith [he y Λ]

/-- The constant that compares the number of sites with the load. -/
noncomputable def siteConst (R : ℕ) : ℝ := ((16 * R + 1 : ℕ) : ℝ) ^ 2

lemma one_le_siteConst (R : ℕ) : 1 ≤ siteConst R := by
  unfold siteConst
  have h : (1 : ℝ) ≤ ((16 * R + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 (16 * R)
  nlinarith

lemma LLab.Ok.card_le {R : ℕ} {l : LLab} (h : LLab.Ok R l) : ((l.1.1).card : ℝ) ≤ siteConst R * l.2 := by
  have h1 := h.2.2.2.card_le
  have h2 : ((l.1.1).card : ℝ) ≤ ((l.2 * (16 * R + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
  refine h2.trans (le_of_eq ?_)
  unfold siteConst; push_cast; ring

lemma TLab.Ok.card_le {m R : ℕ} [NeZero m] {l : TLab m} (h : TLab.Ok R l) :
    ((l.1.1).card : ℝ) ≤ siteConst R * l.2 := by
  have h1 := h.2.2.2.card_le
  have h2 : ((l.1.1).card : ℝ) ≤ ((l.2 * (16 * R + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
  refine h2.trans (le_of_eq ?_)
  unfold siteConst; push_cast; ring

/-- For a label with bonds outside its support, both activities vanish. -/
lemma ActPair.Reg.compat' {M : PCMGroupRep} {R : ℕ} {Per : ℕ → Prop} {A w : ℝ} {P : ActPair M}
    (hP : P.Reg R Per A w) {m : ℕ} [NeZero m] (hm : Per m) (o : TorusSite m) {S : Finset LatticeSite}
    {D : Finset LatticeBond} (hS : LatSmall m S) (hD : BondsIn D S) (l : LLab) (V : TorusConfig M m)
    (h1 : l.1.1 ⊆ S) (h2 : l.1.2 ⊆ D) (hs : IsShort m R l.2) :
    P.tor m (torLabel o l) V = P.lat l (anchoredCfg V o) := by
  by_cases h3 : BondsIn l.1.2 l.1.1
  · exact hP.compat m hm o l V hs (hS.mono h1) h3
  · have h4 : P.lat l (anchoredCfg V o) = 0 := by
      by_contra h; exact h3 (hP.lat_shape l _ h).2.2.1
    rw [h4]
    by_contra h
    refine h3 fun e he => ?_
    obtain ⟨h5, h6⟩ := (hP.tor_shape m hm _ _ h).2.2.1 (torBond o e) (Finset.mem_image_of_mem _ he)
    rw [← torMap_tip] at h6
    obtain ⟨x, hx, hx'⟩ := Finset.mem_image.mp h5
    obtain ⟨y, hy, hy'⟩ := Finset.mem_image.mp h6
    obtain ⟨h7, h8⟩ := hD e (h2 he)
    have e1 : x = e.1 := hS.injOn o (h1 hx) h7 hx'
    have e2 : y = latBondTip e := hS.injOn o (h1 hy) h8 hy'
    exact ⟨e1 ▸ hx, e2 ▸ hy⟩

lemma IsShort.mono {m R s s' : ℕ} (h : IsShort m R s) (hs : s' ≤ s) : IsShort m R s' := by
  unfold IsShort at h ⊢
  refine lt_of_le_of_lt ?_ h
  exact Nat.mul_le_mul_right R (Nat.mul_le_mul_left 64 hs)

/-- **The joined pair is regular.** Its norm is at most twice the norm of the cover labels. -/
theorem joinAct_reg {M : PCMGroupRep} {R : ℕ} {Per : ℕ → Prop} {A w η : ℝ} {G E : ActPair M}
    (hA : 0 ≤ A) (hw : 0 ≤ w) (hη : 0 ≤ η) (hwK : 8 * siteConst R * w ≤ 1)
    (hηK : 8 * siteConst R * η ≤ 1) (hG : G.Reg R Per (A + 1) w) (hE : E.Reg R Per (A + 1) η) :
    (joinAct G E).Reg R Per A (2 * w) := by
  have hK := one_le_siteConst R
  have hη1 : η ≤ 1 := by nlinarith
  constructor
  · intro l q h
    obtain ⟨C, hJ, h1, h2, h3, h4⟩ := exists_label_of_joinW_ne_zero h
    have h5 := latOk_union (R := R) hJ fun i hi => by
      rcases mixW_ne_zero (h4 i hi) with h6 | h6
      · exact hG.lat_shape i q h6.1
      · exact hE.lat_shape i q h6.1
    rwa [h1, h2, h3] at h5
  · intro l q q' h
    refine joinW_congr fun i hi _ => ?_
    unfold mixW
    beta_reduce
    rw [hG.lat_local i q q' fun x hx => h x (hi hx), hE.lat_local i q q' fun x hx => h x (hi hx)]
  · intro l
    refine measurable_joinW (fun i => ?_) _ _ _
    unfold mixW
    split_ifs
    · exact hG.lat_meas i
    · exact ((Real.measurable_exp.comp (hE.lat_meas i).neg)).sub_const 1
  · intro l u v q
    simp only [joinAct, hG.lat_spin, hE.lat_spin]
  · intro l g q
    refine joinW_image (squareSym_injective g).injOn (squareBond_injective g).injOn fun i _ _ _ => ?_
    unfold mixW
    beta_reduce
    rw [hG.lat_square, hE.lat_square]
    simp only [mapLabel, Finset.image_nonempty]
  · obtain ⟨Ng, h1, h2, h3, h4⟩ := hG.lat_bound
    obtain ⟨Ne, k1, k2, k3, k4⟩ := hE.lat_bound
    have hle : ∀ l, Ne l ≤ 1 := fun l => by
      by_cases h : Ne l = 0
      · rw [h]; exact zero_le_one
      · exact (k4.single (by linarith) k1 (k2 l h).2.1).trans hη1
    have hnn : ∀ l, 0 ≤ mixN Ng Ne l := fun l => by
      unfold mixN; split_ifs
      · exact h1 l
      · linarith [k1 l]
    refine ⟨fun l => joinW (mixN Ng Ne) l.1.1 l.1.2 l.2, fun l => joinW_nonneg hnn _ _ _,
      fun l h => ?_, fun l q => abs_joinW_le (abs_mixW_le (fun i => h3 i q) (fun i => k3 i q) hle) _ _ _,
      mixN_hit hK hw hwK hηK h1 k1 (fun l h => (h2 l h).card_le) (fun l h => (k2 l h).card_le) h4 k4⟩
    obtain ⟨C, hJ, c1, c2, c3, c4⟩ := exists_label_of_joinW_ne_zero h
    have h5 := latOk_union (R := R) hJ fun i hi => by
      rcases mixN_ne_zero (c4 i hi) with h6 | h6
      · exact h2 i h6
      · exact k2 i h6
    rwa [c1, c2, c3] at h5
  · intro m _ hm l V h
    obtain ⟨C, hJ, h1, h2, h3, h4⟩ := exists_label_of_joinW_ne_zero h
    have h5 := torOk_union (R := R) hJ fun i hi => by
      rcases mixW_ne_zero (h4 i hi) with h6 | h6
      · exact hG.tor_shape m hm i V h6.1
      · exact hE.tor_shape m hm i V h6.1
    rwa [h1, h2, h3] at h5
  · intro m _ hm l q q' h
    refine joinW_congr fun i hi _ => ?_
    unfold mixW
    beta_reduce
    rw [hG.tor_local m hm i q q' fun x hx => h x (hi hx), hE.tor_local m hm i q q' fun x hx => h x (hi hx)]
  · intro m _ hm l
    refine measurable_joinW (fun i => ?_) _ _ _
    unfold mixW
    split_ifs
    · exact hG.tor_meas m hm i
    · exact ((Real.measurable_exp.comp (hE.tor_meas m hm i).neg)).sub_const 1
  · intro m _ hm
    obtain ⟨Ng, h1, h2, h3, h4⟩ := hG.tor_bound m hm
    obtain ⟨Ne, k1, k2, k3, k4⟩ := hE.tor_bound m hm
    have hle : ∀ l, Ne l ≤ 1 := fun l => by
      by_cases h : Ne l = 0
      · rw [h]; exact zero_le_one
      · exact (k4.single (by linarith) k1 (k2 l h).2.1).trans hη1
    have hnn : ∀ l, 0 ≤ mixN Ng Ne l := fun l => by
      unfold mixN; split_ifs
      · exact h1 l
      · linarith [k1 l]
    refine ⟨fun l => joinW (mixN Ng Ne) l.1.1 l.1.2 l.2, fun l => joinW_nonneg hnn _ _ _,
      fun l h => ?_, fun l q => abs_joinW_le (abs_mixW_le (fun i => h3 i q) (fun i => k3 i q) hle) _ _ _,
      mixN_hit hK hw hwK hηK h1 k1 (fun l h => (h2 l h).card_le) (fun l h => (k2 l h).card_le) h4 k4⟩
    obtain ⟨C, hJ, c1, c2, c3, c4⟩ := exists_label_of_joinW_ne_zero h
    have h5 := torOk_union (R := R) hJ fun i hi => by
      rcases mixN_ne_zero (c4 i hi) with h6 | h6
      · exact h2 i h6
      · exact k2 i h6
    rwa [c1, c2, c3] at h5
  · intro m _ hm o l V hs hS hD
    refine joinW_image (hS.injOn o) (hS.injOn_bond o hD) fun i hi1 hi2 hi3 => ?_
    have hs' : IsShort m R i.2 := hs.mono hi3
    have e1 := hG.compat' hm o hS hD i V hi1 hi2 hs'
    have e2 := hE.compat' hm o hS hD i V hi1 hi2 hs'
    unfold torLabel at e1 e2
    unfold mixW
    beta_reduce
    rw [e1, e2]
    simp only [mapLabel, Finset.image_nonempty]

/-- **Join identity for activity pairs.** -/
theorem joinAct_identity {M : PCMGroupRep} {R : ℕ} {Per : ℕ → Prop} {A w η : ℝ} {G E : ActPair M}
    (hA : 0 ≤ A) (hw : 0 ≤ w) (hη : 0 ≤ η) (hwK : 8 * siteConst R * w ≤ 1)
    (hηK : 8 * siteConst R * η ≤ 1) (hG : G.Reg R Per (A + 1) w) (hE : E.Reg R Per (A + 1) η)
    (m : ℕ) [NeZero m] (hm : Per m) (V : TorusConfig M m) (Bad : Finset (TorusBond m)) :
    ∑ Γ ∈ (Finset.univ : Finset (Finset (TorusSite m) × Finset (TorusBond m))).powerset.filter
        (IsCoverFamily Bad),
      (∏ γ ∈ Γ, ∑' s : ℕ, G.tor m (γ, s) V) *
        Real.exp (-∑ X ∈ (Finset.univ : Finset (Finset (TorusSite m))).filter
          (fun X => ¬Disjoint X (Γ.biUnion Prod.fst)), ∑' s : ℕ, E.tor m ((X, ∅), s) V) =
      mandatorySum (fun S D => ∑' s : ℕ, (joinAct G E).tor m ((S, D), s) V) Bad := by
  have hK := one_le_siteConst R
  have hη1 : η ≤ 1 := by nlinarith
  obtain ⟨Ng, h1, h2, h3, h4⟩ := hG.tor_bound m hm
  obtain ⟨Ne, k1, k2, k3, k4⟩ := hE.tor_bound m hm
  have hle : ∀ l, Ne l ≤ 1 := fun l => by
    by_cases h : Ne l = 0
    · rw [h]; exact zero_le_one
    · exact (k4.single (by linarith) k1 (k2 l h).2.1).trans hη1
  have hnn : ∀ l, 0 ≤ mixN Ng Ne l := fun l => by
    unfold mixN; split_ifs
    · exact h1 l
    · linarith [k1 l]
  have hhit := mixN_hit hK hw hwK hηK h1 k1 (fun l h => (h2 l h).card_le)
    (fun l h => (k2 l h).card_le) h4 k4
  refine join_identity_tsum (fun l h => (hG.tor_shape m hm l V h).2.1)
    (fun l h => (hE.tor_shape m hm l V h).2.1) (fun l l' h h' hd => ?_)
    (fun γ => ?_) (fun γ => ?_) (abs_mixW_le (fun i => h3 i V) (fun i => k3 i V) hle) (fun S D => ?_) Bad
  · rw [Finset.disjoint_left]
    intro e he he'
    exact Finset.disjoint_left.mp hd ((hG.tor_shape m hm l V h).2.2.1 e he).1
      ((hG.tor_shape m hm l' V h').2.2.1 e he').1
  · exact (h4.summable (by linarith) h1 (fun l h => (h2 l h).2.1) γ).of_norm_bounded fun s => h3 _ V
  · exact (k4.summable (by linarith) k1 (fun l h => (k2 l h).2.1) γ).of_norm_bounded fun s => k3 _ V
  · refine hhit.summable hA (fun l => joinW_nonneg hnn _ _ _) (fun l h => ?_) (S, D)
    obtain ⟨C, hJ, c1, c2, c3, c4⟩ := exists_label_of_joinW_ne_zero h
    obtain ⟨i, hi⟩ := hJ.ne
    have h6 : i.1.1.Nonempty := by
      rcases mixN_ne_zero (c4 i hi) with h6 | h6
      · exact (h2 i h6).2.1
      · exact (k2 i h6).2.1
    obtain ⟨x, hx⟩ := h6
    exact ⟨x, by rw [← c1]; exact Finset.mem_biUnion.mpr ⟨i, hi, hx⟩⟩

/-- Every joined label has a nonempty inventory. -/
lemma joinAct_cover {M : PCMGroupRep} {G E : ActPair M} :
    (∀ l q, (joinAct G E).lat l q ≠ 0 → l.1.2.Nonempty) ∧
      ∀ m l V, (joinAct G E).tor m l V ≠ 0 → l.1.2.Nonempty := by
  have key : ∀ {Site Bond : Type} [DecidableEq Site] [DecidableEq Bond] {W : CLabel Site Bond → ℝ}
      {S : Finset Site} {D : Finset Bond} {s : ℕ}, joinW W S D s ≠ 0 → D.Nonempty := by
    intro Site Bond _ _ W S D s h
    obtain ⟨C, hJ, -, h2, -, -⟩ := exists_label_of_joinW_ne_zero h
    obtain ⟨i, hi⟩ := hJ.ne
    have h3 : ∃ i ∈ C, i.1.2.Nonempty := by
      by_cases h0 : i.1.2 = ∅
      · obtain ⟨i', hi', hD, -⟩ := hJ.adm.meet i hi h0
        exact ⟨i', hi', hD⟩
      · exact ⟨i, hi, Finset.nonempty_iff_ne_empty.mpr h0⟩
    obtain ⟨i, hi, x, hx⟩ := h3
    exact ⟨x, by rw [← h2]; exact Finset.mem_biUnion.mpr ⟨i, hi, hx⟩⟩
  exact ⟨fun l q h => key h, fun m l V h => key h⟩

end PCMMassGap
