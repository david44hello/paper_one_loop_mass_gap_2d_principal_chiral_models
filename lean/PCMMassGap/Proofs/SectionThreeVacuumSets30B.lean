-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumFacts30B
public import PCMMassGap.Proofs.SectionThreeVacuumBall30B
import Mathlib

/-!
# Section 3, the vacuum part: families of letters

* `supp_record`, `supp_conn`: a connected family of `s` letters has a connected support with a record of load
  `s`.
* `fam_hit`: the norm of the sum over all connected families, with a weight for each letter.
* `fams_transport`: families with a small support on the torus are the placements of families over `ℤ²`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical

/-- Connected families with `s` members and support `X`. -/
noncomputable def famsOf {ι S : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq S] (supp : ι → Finset S) (s : ℕ)
    (X : Finset S) : Finset (Finset ι) :=
  (Finset.univ : Finset (Finset ι)).filter fun A => A.card = s ∧ A.Nonempty ∧ IsSuppConnected supp A ∧
    A.biUnion supp = X

lemma mem_famsOf {ι S : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq S] {supp : ι → Finset S} {s : ℕ}
    {X : Finset S} {A : Finset ι} : A ∈ famsOf supp s X ↔
      A.card = s ∧ A.Nonempty ∧ IsSuppConnected supp A ∧ A.biUnion supp = X := by simp [famsOf]

/-! ### 1. Supports -/

section Supp

variable {m L : ℕ} [NeZero m] [NeZero L] {R : ℕ}

lemma mem_letterSupp {i : StepModel.VacIdx m L} {Y : TorusSite m} :
    Y ∈ StepModel.letterSupp (L := L) m R i ↔ torusSiteDist m (StepModel.vacAnchor m i) Y ≤ R := by
  simp [StepModel.letterSupp]

lemma anchor_mem_supp (i : StepModel.VacIdx m L) :
    StepModel.vacAnchor m i ∈ StepModel.letterSupp (L := L) m R i := by
  rw [mem_letterSupp, torusSiteDist_self]; exact Nat.zero_le _

/-- The support of a letter is the placement of a ball of `ℤ²`. -/
lemma letterSupp_eq_image (i : StepModel.VacIdx m L) :
    StepModel.letterSupp (L := L) m R i = (latticeBall R).image (torMap (StepModel.vacAnchor m i)) := by
  ext Y
  rw [mem_letterSupp, Finset.mem_image]
  constructor
  · intro h
    obtain ⟨y, hy, hd⟩ := exists_torMap_eq (StepModel.vacAnchor m i) Y
    refine ⟨y, ?_, hy⟩
    rw [Extract.mem_ball]
    have h1 : Extract.len y = latDistNat y (0, 0) := by unfold Extract.len latDistNat; rw [sub_zero, sub_zero]
    omega
  · rintro ⟨y, hy, rfl⟩
    rw [Extract.mem_ball] at hy
    have h1 := torusSiteDist_proj_le (StepModel.vacAnchor m i) (0, 0) y
    have h2 : (StepModel.vacAnchor m i) + projTorus m (0, 0) = StepModel.vacAnchor m i := torMap_zero _
    rw [h2] at h1
    refine le_trans h1 (le_trans (le_of_eq ?_) hy)
    unfold Extract.len latDistNat; simp

lemma letterSupp_card (i : StepModel.VacIdx m L) :
    (StepModel.letterSupp (L := L) m R i).card ≤ (2 * R + 1) ^ 2 := by
  rw [letterSupp_eq_image]
  refine Finset.card_image_le.trans ?_
  have hsub : latticeBall R ⊆ Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R := fun x hx => by
    rw [Extract.mem_ball] at hx
    unfold Extract.len at hx
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega
  refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
  rw [Finset.card_product, Int.card_Icc, sq]
  congr 1 <;> omega

lemma torConn_of_latConnected {X : Finset LatticeSite} (hm : 4 ≤ m) (hX : LatConnected X) (o : TorusSite m) :
    TorConn m (X.image (torMap o)) := by
  have h1 := torusConnected_image hm o hX
  have hsymm : ∀ a b : TorusSite m, (a ∈ X.image (torMap o) ∧ b ∈ X.image (torMap o) ∧ torusSiteDist m a b = 1) →
      (b ∈ X.image (torMap o) ∧ a ∈ X.image (torMap o) ∧ torusSiteDist m b a = 1) := fun a b h =>
    ⟨h.2.1, h.1, by rw [torusSiteDist_symm]; exact h.2.2⟩
  intro u hu v hv
  have hs : Std.Symm fun a b : TorusSite m => a ∈ X.image (torMap o) ∧ b ∈ X.image (torMap o) ∧
      torusSiteDist m a b = 1 := ⟨hsymm⟩
  exact ((Relation.ReflTransGen.stdSymm (r := fun a b : TorusSite m => a ∈ X.image (torMap o) ∧
    b ∈ X.image (torMap o) ∧ torusSiteDist m a b = 1)).symm _ _ (h1 u hu)).trans (h1 v hv)

lemma letterSupp_conn (hm : 4 ≤ m) (i : StepModel.VacIdx m L) :
    TorConn m (StepModel.letterSupp (L := L) m R i) := by
  rw [letterSupp_eq_image]
  exact torConn_of_latConnected hm (Extract.ball_connected R) _

lemma letterSupp_record (i : StepModel.VacIdx m L) :
    TorusRecord m R (StepModel.letterSupp (L := L) m R i) 1 := by
  refine torusRecord_of_ball (StepModel.vacAnchor m i) fun Y hY => ?_
  rw [mem_letterSupp, torusSiteDist_symm] at hY
  omega

/-- A connected family of letters has a connected support with a record of load the number of letters. -/
lemma supp_record (hm : 4 ≤ m) {A : Finset (StepModel.VacIdx m L)} (hA : A.Nonempty)
    (hc : IsSuppConnected (StepModel.letterSupp (L := L) m R) A) :
    TorConn m (A.biUnion (StepModel.letterSupp (L := L) m R)) ∧
      TorusRecord m R (A.biUnion (StepModel.letterSupp (L := L) m R)) A.card := by
  obtain ⟨i₀, hi₀⟩ := hA
  refine connected_induction hc (fun C => TorConn m (C.biUnion (StepModel.letterSupp (L := L) m R)) ∧
    TorusRecord m R (C.biUnion (StepModel.letterSupp (L := L) m R)) C.card) hi₀ ?_ ?_
  · rw [Finset.singleton_biUnion, Finset.card_singleton]
    exact ⟨letterSupp_conn hm i₀, letterSupp_record i₀⟩
  · rintro C - ⟨h1, h2⟩ l _ hl ⟨l', hl', hd⟩
    obtain ⟨p, hp, hp'⟩ := Finset.not_disjoint_iff.mp hd
    have hpC : p ∈ C.biUnion (StepModel.letterSupp (L := L) m R) := Finset.mem_biUnion.mpr ⟨l', hl', hp⟩
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem hl, add_comm]
    exact ⟨(letterSupp_conn hm l).union h1 hp' hpC, (letterSupp_record l).union h2 hp' hpC⟩

/-- Support of a family. -/
lemma famsOf_shape (hm : 4 ≤ m) {s : ℕ} {X : Finset (TorusSite m)} {A : Finset (StepModel.VacIdx m L)}
    (hA : A ∈ famsOf (StepModel.letterSupp (L := L) m R) s X) :
    1 ≤ s ∧ X.Nonempty ∧ TorConn m X ∧ TorusRecord m R X s := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_famsOf.mp hA
  obtain ⟨h5, h6⟩ := supp_record hm h2 h3
  rw [h4] at h5 h6
  rw [h1] at h6
  refine ⟨h1 ▸ Finset.card_pos.mpr h2, ?_, h5, h6⟩
  obtain ⟨i, hi⟩ := h2
  rw [← h4]
  exact ⟨_, Finset.mem_biUnion.mpr ⟨i, hi, anchor_mem_supp i⟩⟩

end Supp

/-! ### 2. Anchors and relative indices -/

section Place

variable {m L : ℕ} [NeZero m] [NeZero L]

lemma vac_pt_injective (Y : TorusSite m) : Function.Injective (vac_pt m L Y) := by
  intro p p' h
  have hc : ∀ (a : ZMod m) (r r' : Fin L), ((a.val * L + r.val : ℕ) : ZMod (m * L)) =
      ((a.val * L + r'.val : ℕ) : ZMod (m * L)) → r = r' := by
    intro a r r' h1
    have hlt : ∀ r : Fin L, a.val * L + r.val < m * L := fun r => by
      have := a.val_lt; have := r.isLt; nlinarith
    have h2 := congrArg ZMod.val h1
    rw [ZMod.val_natCast_of_lt (hlt r), ZMod.val_natCast_of_lt (hlt r')] at h2
    exact Fin.ext (by omega)
  exact Prod.ext (hc Y.1 _ _ (congrArg Prod.fst h)) (hc Y.2 _ _ (congrArg Prod.snd h))

lemma placeIdx_injective (Y : TorusSite m) : Function.Injective (placeIdx m L Y) := by
  intro l l' h
  rcases l with ((⟨g, c, p⟩ | g) | ⟨g, c⟩ | (⟨g, c, p⟩ | g) | p | p) <;>
    rcases l' with ((⟨g', c', p'⟩ | g') | ⟨g', c'⟩ | (⟨g', c', p'⟩ | g') | p' | p') <;>
    simp only [placeIdx, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · obtain ⟨rfl, rfl, h⟩ := h; rw [vac_pt_injective _ h]
  · obtain ⟨rfl, -⟩ := h; rfl
  · obtain ⟨rfl, rfl, -⟩ := h; rfl
  · obtain ⟨rfl, rfl, h⟩ := h; rw [vac_pt_injective _ h]
  · obtain ⟨rfl, -⟩ := h; rfl
  · rw [vac_pt_injective _ h]
  · rw [vac_pt_injective _ h]

lemma coarseTurn_inv' (g : Fin 8) (Y : TorusSite m) : coarseTurn m (vac_inv g) (coarseTurn m g Y) = Y := by
  unfold coarseTurn
  rw [vac_act_mul, vac_inv_mul, vac_act_zero]

/-- Every vertex is placed at its anchor. -/
lemma exists_placeIdx (i : StepModel.VacIdx m L) :
    ∃ l : LocIdx L, i = placeIdx m L (StepModel.vacAnchor m i) l := by
  have hf : ∀ (g : Fin 8) (x : TorusSite (m * L)), ∃ p : Fin L × Fin L,
      x = vac_pt m L (coarseTurn m (vac_inv g) (blockOfFine m L (fineTurn m L g x))) p := fun g x => by
    rw [vac_blockOf_turn, coarseTurn_inv']; exact vac_exists_pt x
  have ho : ∀ (g : Fin 8) (Y : TorusSite m),
      Y = coarseTurn m (vac_inv g) (blockOfFine m L (blockCorner m L (coarseTurn m g Y))) := fun g Y => by
    rw [vac_blockOf_corner, coarseTurn_inv']
  rcases i with ((⟨g, c, x⟩ | ⟨g, Y⟩) | ⟨g, c, Y⟩ | (⟨g, c, x⟩ | ⟨g, Y⟩) | x | x)
  · obtain ⟨p, hp⟩ := hf g x
    exact ⟨.inl (.inl (g, c, p)), congrArg (fun x => Sum.inl (Sum.inl (g, c, x))) hp⟩
  · exact ⟨.inl (.inr g), congrArg (fun Y => Sum.inl (Sum.inr (g, Y))) (ho g Y)⟩
  · exact ⟨.inr (.inl (g, c)), congrArg (fun Y => Sum.inr (Sum.inl (g, c, Y))) (ho g Y)⟩
  · obtain ⟨p, hp⟩ := hf g x
    exact ⟨.inr (.inr (.inl (.inl (g, c, p)))),
      congrArg (fun x => Sum.inr (Sum.inr (Sum.inl (Sum.inl (g, c, x))))) hp⟩
  · exact ⟨.inr (.inr (.inl (.inr g))), congrArg (fun Y => Sum.inr (Sum.inr (Sum.inl (Sum.inr (g, Y))))) (ho g Y)⟩
  · obtain ⟨p, hp⟩ := vac_exists_pt x
    exact ⟨.inr (.inr (.inr (.inl p))), congrArg (fun x => Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))) hp⟩
  · obtain ⟨p, hp⟩ := vac_exists_pt x
    exact ⟨.inr (.inr (.inr (.inr p))), congrArg (fun x => Sum.inr (Sum.inr (Sum.inr (Sum.inr x)))) hp⟩

/-- At most `(2 R + 1)² |LocIdx|` letters meet a site. -/
lemma card_hit_le (R : ℕ) (x : TorusSite m) :
    ((Finset.univ : Finset (StepModel.VacIdx m L)).filter fun i => x ∈ StepModel.letterSupp (L := L) m R i).card ≤
      (2 * R + 1) ^ 2 * Fintype.card (LocIdx L) := by
  let B : Finset (TorusSite m) := (latticeBall R).image (torMap x)
  have hB : B.card ≤ (2 * R + 1) ^ 2 := by
    have h1 := letterSupp_card (R := R) (placeIdx m L x (.inr (.inr (.inr (.inl (⟨0, NeZero.pos L⟩, ⟨0, NeZero.pos L⟩))))))
    rwa [letterSupp_eq_image, vacAnchor_placeIdx] at h1
  have hsub : ((Finset.univ : Finset (StepModel.VacIdx m L)).filter fun i =>
      x ∈ StepModel.letterSupp (L := L) m R i) ⊆
      (B ×ˢ (Finset.univ : Finset (LocIdx L))).image fun p => placeIdx m L p.1 p.2 := by
    intro i hi
    have h1 := (Finset.mem_filter.mp hi).2
    obtain ⟨l, hl⟩ := exists_placeIdx i
    refine Finset.mem_image.mpr ⟨(StepModel.vacAnchor m i, l), Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, hl.symm⟩
    have h2 : StepModel.vacAnchor m i ∈ StepModel.letterSupp (L := L) m R (placeIdx m L x l) := by
      rw [mem_letterSupp, vacAnchor_placeIdx, torusSiteDist_symm]
      exact mem_letterSupp.mp h1
    rwa [letterSupp_eq_image, vacAnchor_placeIdx] at h2
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, Finset.card_univ]
  exact Nat.mul_le_mul_right _ hB

end Place

/-! ### 3. The norm of the sum over all families -/

/-- Sum over the connected families of one support and size, with weight `β` for each letter. -/
noncomputable def famMaj {ι S : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq S] (supp : ι → Finset S) (β : ℝ)
    (X : Finset S) (s : ℕ) : ℝ := (famsOf supp s X).card * β ^ s

theorem fam_hit {ι S : Type} [Fintype ι] [DecidableEq ι] [DecidableEq S] (supp : ι → Finset S) {K N : ℕ}
    (hK : ∀ i, (supp i).card ≤ K) (hN : ∀ x : S, ((Finset.univ : Finset ι).filter fun i => x ∈ supp i).card ≤ N)
    {β A : ℝ} (hβ : 0 ≤ β) (hsmall : K * (N * (β * Real.exp (A + 1))) ≤ 1) :
    PolyHit A (N * (β * Real.exp (A + 1))) (famMaj supp β) := by
  intro x Λ
  set q : ℝ := N * (β * Real.exp (A + 1)) with hq
  have hq0 : 0 ≤ q := by positivity
  let a : ι → ℝ := fun _ => β * Real.exp A
  have hmain := (connected_subset_weight_sum_le supp (fun _ => 1) a (K := K) (q := q) (Nat.cast_nonneg K) hq0 hsmall
    (fun _ => zero_le_one) (fun _ => by positivity) (fun i => by rw [mul_one]; exact_mod_cast hK i) Finset.univ
    (fun y => by
      change ∑ i ∈ (Finset.univ : Finset ι).filter (fun i => y ∈ supp i), β * Real.exp A * Real.exp 1 ≤ q
      rw [Finset.sum_const, nsmul_eq_mul]
      calc _ ≤ (N : ℝ) * (β * Real.exp A * Real.exp 1) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hN y) (by positivity)
        _ = q := by rw [hq, mul_assoc β, ← Real.exp_add])).2 x
  refine le_trans ?_ hmain
  -- every family with the site is counted at one of its members
  let U : Finset (Finset ι) := (Finset.univ : Finset (Finset ι)).filter fun C =>
    IsSuppConnected supp C ∧ ∃ i ∈ C, x ∈ supp i
  have h1 : ∑ p ∈ Λ.filter (fun p => x ∈ p.1), Real.exp (A * p.2) * famMaj supp β p.1 p.2 ≤
      ∑ C ∈ U, ∏ _u ∈ C, a _u := by
    have h2 : ∀ p : Finset S × ℕ, Real.exp (A * p.2) * famMaj supp β p.1 p.2 =
        ∑ C ∈ famsOf supp p.2 p.1, ∏ u ∈ C, a u := by
      intro p
      have h3 : ∀ C ∈ famsOf supp p.2 p.1, ∏ u ∈ C, a u = Real.exp (A * p.2) * β ^ p.2 := fun C hC => by
        rw [Finset.prod_const, (mem_famsOf.mp hC).1, mul_pow, ← Real.exp_nat_mul]; ring_nf
      rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul]
      unfold famMaj; ring
    simp only [h2]
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_le_sum_of_subset_of_nonneg (fun C hC => ?_) fun C _ _ =>
        Finset.prod_nonneg fun _ _ => by positivity
      obtain ⟨p, hp, hC⟩ := Finset.mem_biUnion.mp hC
      obtain ⟨-, -, h4, h5⟩ := mem_famsOf.mp hC
      have h6 := (Finset.mem_filter.mp hp).2
      rw [← h5] at h6
      obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp h6
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4, i, hi, hx⟩
    · intro p _ p' _ hne
      refine Finset.disjoint_left.mpr fun C hC hC' => hne ?_
      obtain ⟨h4, -, -, h5⟩ := mem_famsOf.mp hC
      obtain ⟨h4', -, -, h5'⟩ := mem_famsOf.mp hC'
      exact Prod.ext (h5.symm.trans h5') (h4.symm.trans h4')
  refine h1.trans ?_
  unfold connSubsetWeightSum
  rw [Finset.sum_sigma']
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hU : U = ∅ := Finset.eq_empty_of_forall_notMem fun C hC => by
      obtain ⟨i, -⟩ := (Finset.mem_filter.mp hC).2.2
      exact hι.false i
    rw [hU, Finset.sum_empty]
    exact Finset.sum_nonneg fun p _ => Finset.prod_nonneg fun _ _ => by positivity
  choose! pick hpick hpick' using fun (C : Finset ι) (hC : C ∈ U) => (Finset.mem_filter.mp hC).2.2
  refine Finset.sum_le_sum_of_injOn (fun C => (⟨pick C, C⟩ : (_ : ι) × Finset ι))
    (fun C _ C' _ h => congrArg Sigma.snd h) (fun p hp => ?_) (fun C _ => le_rfl)
    fun p _ _ => Finset.prod_nonneg fun _ _ => by positivity
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hp
  refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpick' C hC⟩, ?_⟩
  simp only [Finset.mem_filter, Finset.powerset_univ, Finset.mem_univ, true_and]
  exact ⟨hpick C hC, (Finset.mem_filter.mp hC).2.1⟩

end PCMMassGap
