-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSectorBase30B
import PCMMassGap.Proofs.SectionThreeC8Calculus30B
import Mathlib

/-!
# Sector identity: finite sums over labels

`v1.tex` lines 903-913. Tools for the expansion of the cover and of the old errors.

* `secv_mandatory_expand`: a cover whose weights are finite sums over labels is a sum over families of labels.
* `secv_ball`, `secv_load`: a short label fits into the torus.
* `secv_tsum_err`, `secv_tsum_cov`: a sum over all lattice labels is a finite sum over those that fit.
* `secv_wind_summable`: old winding errors are summable on good configurations.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical

/-! ### 1. Expansion of a cover over families of labels -/

/-- A product over `Γ` of sums over the fibers of `φ` is a sum over the sets that `φ` maps bijectively to `Γ`. -/
lemma secv_fiber {A B : Type*} [Fintype A] (φ : A → B) (K : A → Prop) (w : A → ℝ) (Γ : Finset B) :
    ∏ γ ∈ Γ, ∑ α ∈ Finset.univ.filter (fun α => K α ∧ φ α = γ), w α =
      ∑ C ∈ Finset.univ.filter (fun C : Finset A =>
        (∀ α ∈ C, K α) ∧ Set.InjOn φ ↑C ∧ C.image φ = Γ), ∏ α ∈ C, w α := by
  rw [Finset.prod_sum]
  have key : ∀ p ∈ Γ.pi (fun γ => Finset.univ.filter (fun α => K α ∧ φ α = γ)),
      ∀ γ hγ, K (p γ hγ) ∧ φ (p γ hγ) = γ := fun p hp γ hγ =>
    (Finset.mem_filter.1 (Finset.mem_pi.1 hp γ hγ)).2
  refine Finset.sum_bij (fun p _ => Γ.attach.image fun x => p x.1 x.2) ?_ ?_ ?_ ?_
  · intro p hp
    have h := key p hp
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · intro α hα
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hα
      exact (h x.1 x.2).1
    · intro α hα β hβ hαβ
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hα)
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hβ)
      have hxy : x = y := Subtype.ext (((h x.1 x.2).2.symm.trans hαβ).trans (h y.1 y.2).2)
      rw [hxy]
    · ext γ
      constructor
      · intro hγ
        obtain ⟨α, hα, rfl⟩ := Finset.mem_image.1 hγ
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hα
        rw [(h x.1 x.2).2]; exact x.2
      · intro hγ
        exact Finset.mem_image.2 ⟨p γ hγ, Finset.mem_image.2 ⟨⟨γ, hγ⟩, Finset.mem_attach _ _, rfl⟩, (h γ hγ).2⟩
  · intro p hp p' hp' hpp
    funext γ hγ
    have h1 : p γ hγ ∈ Γ.attach.image fun x => p' x.1 x.2 := by
      rw [← hpp]; exact Finset.mem_image.2 ⟨⟨γ, hγ⟩, Finset.mem_attach _ _, rfl⟩
    obtain ⟨y, -, hy⟩ := Finset.mem_image.1 h1
    have h2 : y = ⟨γ, hγ⟩ := Subtype.ext (by
      rw [← (key p' hp' y.1 y.2).2, hy, (key p hp γ hγ).2])
    rw [h2] at hy
    exact hy.symm
  · intro C hC
    obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hC
    have h4 : ∀ γ ∈ Γ, ∃ α ∈ C, φ α = γ := fun γ hγ => Finset.mem_image.1 (by rw [h3]; exact hγ)
    choose p hp hφ using h4
    refine ⟨p, Finset.mem_pi.2 fun γ hγ =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, h1 _ (hp γ hγ), hφ γ hγ⟩, ?_⟩
    ext α
    constructor
    · intro hα
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hα
      exact hp x.1 x.2
    · intro hα
      have h5 : φ α ∈ Γ := by rw [← h3]; exact Finset.mem_image_of_mem _ hα
      exact Finset.mem_image.2 ⟨⟨φ α, h5⟩, Finset.mem_attach _ _,
        h2 (Finset.mem_coe.2 (hp _ h5)) (Finset.mem_coe.2 hα) (hφ _ h5)⟩
  · intro p hp
    have h := key p hp
    refine (Finset.prod_image ?_).symm
    intro x _ y _ hxy
    have h1 : φ (p x.1 x.2) = φ (p y.1 y.2) := congrArg φ hxy
    exact Subtype.ext (((h x.1 x.2).2.symm.trans h1).trans (h y.1 y.2).2)

/-- **Expansion of a cover.** If every weight is the sum over the labels `α` with support `S α` and inventory
`I α`, the cover is the sum over the families of labels with nonempty disjoint supports and inventories. -/
lemma secv_mandatory_expand {Site Bond A : Type*} [Fintype Site] [DecidableEq Site] [Fintype Bond]
    [DecidableEq Bond] [Fintype A] (K : A → Prop) (S : A → Finset Site) (I : A → Finset Bond) (w : A → ℝ)
    (k : Finset Site → Finset Bond → ℝ) (Bad : Finset Bond)
    (hk : ∀ X D, k X D = ∑ α ∈ Finset.univ.filter (fun α => K α ∧ (S α, I α) = (X, D)), w α) :
    mandatorySum k Bad = ∑ C : Finset A,
      if ((∀ α ∈ C, K α) ∧ (∀ α ∈ C, (S α).Nonempty ∧ (I α).Nonempty) ∧
          ∀ α ∈ C, ∀ β ∈ C, α ≠ β → Disjoint (S α) (S β) ∧ Disjoint (I α) (I β)) ∧ C.biUnion I = Bad then
        ∏ α ∈ C, w α else 0 := by
  rw [← Finset.sum_filter]
  unfold mandatorySum
  have h1 : ∀ Γ : Finset (Finset Site × Finset Bond), ∏ γ ∈ Γ, k γ.1 γ.2 =
      ∑ C ∈ Finset.univ.filter (fun C : Finset A => (∀ α ∈ C, K α) ∧
        Set.InjOn (fun α => (S α, I α)) ↑C ∧ C.image (fun α => (S α, I α)) = Γ), ∏ α ∈ C, w α := fun Γ => by
    refine (Finset.prod_congr rfl fun γ _ => hk γ.1 γ.2).trans ?_
    convert secv_fiber (fun α => (S α, I α)) K w Γ
  rw [Finset.sum_congr rfl fun Γ _ => h1 Γ]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun C : Finset A => C.image fun α => (S α, I α))
    (t := (Finset.univ : Finset (Finset (Finset Site × Finset Bond))).filter
      (fun Γ : Finset (Finset Site × Finset Bond) =>
        (∀ γ ∈ Γ, γ.1.Nonempty ∧ γ.2.Nonempty) ∧
        (↑Γ : Set (Finset Site × Finset Bond)).PairwiseDisjoint Prod.fst ∧
        (↑Γ : Set (Finset Site × Finset Bond)).PairwiseDisjoint Prod.snd ∧ Γ.biUnion Prod.snd = Bad))]
  · refine Finset.sum_congr rfl fun Γ hΓ => Finset.sum_congr ?_ fun _ _ => rfl
    obtain ⟨-, g1, g2, g3, g4⟩ := Finset.mem_filter.1 hΓ
    ext C
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨-, c1, c2, c3⟩
      have hmem : ∀ α ∈ C, (S α, I α) ∈ Γ := fun α hα => by
        rw [← c3]; exact Finset.mem_image.2 ⟨α, hα, rfl⟩
      refine ⟨⟨Finset.mem_univ _, ⟨c1, fun α hα => g1 _ (hmem α hα), fun α hα β hβ hne => ?_⟩, ?_⟩, c3⟩
      · have hne' : (S α, I α) ≠ (S β, I β) := fun h => hne (c2 hα hβ h)
        exact ⟨g2 (hmem α hα) (hmem β hβ) hne', g3 (hmem α hα) (hmem β hβ) hne'⟩
      · rw [← g4, ← c3, Finset.image_biUnion]
    · rintro ⟨⟨-, ⟨c1, c2, c3⟩, -⟩, c5⟩
      refine ⟨Finset.mem_univ _, c1, fun α hα β hβ h => ?_, c5⟩
      by_contra hne
      have h2 : S α = S β := congrArg Prod.fst h
      have h3 := (c3 α hα β hβ hne).1
      rw [h2, Finset.disjoint_self_iff_empty] at h3
      exact (c2 β hβ).1.ne_empty h3
  · intro C hC
    obtain ⟨-, ⟨-, c2, c3⟩, c4⟩ := Finset.mem_filter.1 hC
    have hdis : ∀ γ ∈ C.image (fun α => (S α, I α)), ∀ γ' ∈ C.image (fun α => (S α, I α)), γ ≠ γ' →
        Disjoint γ.1 γ'.1 ∧ Disjoint γ.2 γ'.2 := by
      intro γ hγ γ' hγ' hne
      obtain ⟨α, hα, rfl⟩ := Finset.mem_image.1 hγ
      obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 hγ'
      exact c3 α hα β hβ fun h => hne (by rw [h])
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun γ hγ => ?_,
      fun γ hγ γ' hγ' hne => (hdis γ hγ γ' hγ' hne).1, fun γ hγ γ' hγ' hne => (hdis γ hγ γ' hγ' hne).2, ?_⟩
    · obtain ⟨α, hα, rfl⟩ := Finset.mem_image.1 hγ
      exact c2 α hα
    · rw [Finset.image_biUnion]; exact c4

/-! ### 2. Short labels fit into the torus -/

/-- A short label that contains the origin lies in the ball of radius `n`. -/
lemma secv_ball {n R s : ℕ} {X : Finset LatticeSite} (hs : IsShort n R s) (h0 : ((0, 0) : LatticeSite) ∈ X)
    (hX : LatRecord R X s) : X ⊆ latticeBall n := by
  intro x hx
  have h1 := hX.dist_le hx h0
  rw [sub_zero, sub_zero] at h1
  refine (mem_latticeBall_iff n x).2 (h1.trans ?_)
  have h2 : 64 * s * R < n := hs
  have h3 : 16 * R * s ≤ n := by nlinarith
  exact_mod_cast h3

/-- The load of a short label is below `n`. -/
lemma secv_load {n R s : ℕ} (hR : 1 ≤ R) (hs : IsShort n R s) : s < n := by
  have h2 : 64 * s * R < n := hs
  nlinarith

/-- A sum over all lattice labels of errors is a finite sum over those that fit. -/
lemma secv_tsum_err (n : ℕ) (F : Finset LatticeSite × ℕ → ℝ)
    (hF : ∀ X s, F (X, s) ≠ 0 → X ⊆ latticeBall n ∧ s < n) :
    ∑' l, F l = ∑ X : LatSub n, ∑ s : Fin n, F (X.1, (s : ℕ)) := by
  let g : LatSub n × Fin n → Finset LatticeSite × ℕ := fun i => (i.1.1, (i.2 : ℕ))
  have hg : Function.Injective g := fun i j h =>
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  rw [← hg.tsum_eq, tsum_fintype, Fintype.sum_prod_type]
  rintro ⟨X, s⟩ hl
  obtain ⟨h1, h2⟩ := hF X s hl
  exact ⟨(⟨X, Finset.mem_powerset.2 h1⟩, ⟨s, h2⟩), rfl⟩

/-- A sum over all lattice labels of a cover is a finite sum over those that fit. -/
lemma secv_tsum_cov (n : ℕ) (F : (Finset LatticeSite × Finset LatticeBond) × ℕ → ℝ)
    (hF : ∀ X D s, F ((X, D), s) ≠ 0 →
      X ⊆ latticeBall n ∧ D ⊆ latticeBall n ×ˢ (Finset.univ : Finset Bool) ∧ s < n) :
    ∑' l, F l = ∑ X : LatSub n, ∑ D : LatInv n, ∑ s : Fin n, F ((X.1, D.1), (s : ℕ)) := by
  let g : LatSub n × LatInv n × Fin n → (Finset LatticeSite × Finset LatticeBond) × ℕ :=
    fun i => ((i.1.1, i.2.1.1), (i.2.2 : ℕ))
  have hg : Function.Injective g := fun i j h =>
    Prod.ext (Subtype.ext (congrArg (fun l => l.1.1) h))
      (Prod.ext (Subtype.ext (congrArg (fun l => l.1.2) h)) (Fin.ext (congrArg Prod.snd h)))
  rw [← hg.tsum_eq, tsum_fintype, Fintype.sum_prod_type]
  · exact Finset.sum_congr rfl fun X _ => Fintype.sum_prod_type _
  · rintro ⟨⟨X, D⟩, s⟩ hl
    obtain ⟨h1, h2, h3⟩ := hF X D s hl
    exact ⟨(⟨X, Finset.mem_powerset.2 h1⟩, ⟨D, Finset.mem_powerset.2 h2⟩, ⟨s, h3⟩), rfl⟩

/-! ### 3. Sums over the covering atoms -/

/-- The covering atoms with a given support and inventory: the bulk labels, and one winding atom. -/
lemma secv_atom_sum {m L : ℕ} [NeZero m] [NeZero L] (w : Atom m L → ℝ) (X : Finset (TorusSite (m * L)))
    (D : Finset (TorusBond (m * L))) :
    ∑ α ∈ Finset.univ.filter (fun α : Atom m L => α.IsCov ∧ (α.covSites, α.covInv) = (X, D)), w α =
      (∑ i : TorusSite (m * L) × LatSub (m * L) × LatInv (m * L) × Fin (m * L) × Fin 8,
        if (i.2.1.1.image fun z => i.1 + projTorus (m * L) z) = X ∧
            (i.2.2.1.1.image fun e => (i.1 + projTorus (m * L) e.1, e.2)) = D then
          w (.covB i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2) else 0) + w (.covW X D) := by
  let f : TorusSite (m * L) × LatSub (m * L) × LatInv (m * L) × Fin (m * L) × Fin 8 → Atom m L :=
    fun i => .covB i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2
  have hf : Function.Injective f := by
    rintro ⟨x, X₁, D₁, s, g⟩ ⟨x', X₁', D₁', s', g'⟩ h
    simp only [f, Atom.covB.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    rfl
  have hset : Finset.univ.filter (fun α : Atom m L => α.IsCov ∧ (α.covSites, α.covInv) = (X, D)) =
      (Finset.univ.filter fun i => (f i).covSites = X ∧ (f i).covInv = D).image f ∪ {.covW X D} := by
    ext α
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨-, h1, h2, h3⟩
      cases α with
      | covB x X₁ D₁ s g =>
        exact Or.inl ⟨(x, X₁, D₁, s, g), Finset.mem_filter.2 ⟨Finset.mem_univ _, h2, h3⟩, rfl⟩
      | covW X₁ D₁ =>
        have h2' : X₁ = X := h2
        have h3' : D₁ = D := h3
        exact Or.inr (by rw [h2', h3'])
      | _ => exact absurd h1 not_false
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨Finset.mem_univ _, trivial, (Finset.mem_filter.1 hi).2⟩
      · exact ⟨Finset.mem_univ _, trivial, rfl, rfl⟩
  have hdis : Disjoint ((Finset.univ.filter fun i => (f i).covSites = X ∧ (f i).covInv = D).image f)
      {(.covW X D : Atom m L)} := by
    rw [Finset.disjoint_singleton_right]
    intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
    exact absurd hi (by simp [f])
  rw [hset, Finset.sum_union hdis, Finset.sum_singleton, Finset.sum_image fun i _ j _ h => hf h,
    Finset.sum_filter]
  rfl

/-! ### 4. Winding errors -/

/-- A sequence is summable if its values are bounded by numbers with bounded weighted sums. -/
lemma secv_summable {f N : ℕ → ℝ} {A cap : ℝ} (hA : 0 ≤ A) (hN : ∀ s, 0 ≤ N s) (hf : ∀ s, |f s| ≤ N s)
    (hsum : ∀ Λ : Finset ℕ, ∑ s ∈ Λ, Real.exp (A * s) * N s ≤ cap) : Summable f := by
  have h1 : Summable N := summable_of_sum_le hN fun Λ => (Finset.sum_le_sum fun s _ => by
    have h2 : 1 ≤ Real.exp (A * s) := Real.one_le_exp (mul_nonneg hA (Nat.cast_nonneg s))
    nlinarith [hN s]).trans (hsum Λ)
  exact Summable.of_norm_bounded h1 fun s => by rw [Real.norm_eq_abs]; exact hf s

/-- The old winding errors of one support are summable over the load where the mask holds. -/
lemma secv_wind_summable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    {L : ℕ} {Cadm P H : ℝ} {S : ClassState M} {N : ClassNorms M} (hN : N.For T L Cadm P H S)
    (ht : 0 < terminalCutoff P H) {n : ℕ} [NeZero n] (hn : LevelPeriod M L Cadm H n) (o : TorusSite n)
    (X : Finset (TorusSite n)) (V : TorusConfig M n) (hV : GoodOnTorus M n (terminalCutoff P H) X V) :
    Summable fun s : ℕ => S.err.wind n o X s V := by
  refine secv_summable (A := classExponent) (cap := errCap H) (N := fun s => N.errW n o (X, s))
    (by unfold classExponent; norm_num) (fun s => hN.errW_nonneg n o _) (fun s => ?_) fun Λ => ?_
  · refine (hN.errW_bound n hn o X s).abs_le ?_
    intro e h1 h2
    exact (hV e h1 h2).trans_lt (by linarith)
  · have h1 := hN.errW_sum n hn o (Λ.image fun s => (X, s))
    rwa [Finset.sum_image fun s _ s' _ h => congrArg Prod.snd h] at h1

/-- A sum over a finite set times `ℕ` is an iterated sum. -/
lemma secv_tsum_prod {ι : Type*} [Fintype ι] (F : ι × ℕ → ℝ) (hF : ∀ i, Summable fun s => F (i, s)) :
    ∑' l, F l = ∑ i, ∑' s, F (i, s) := by
  have h1 : Summable F := by
    let e : ι → ℕ → ℝ := fun i s => F (i, s)
    have h2 : ∀ i : ι, Summable fun l : ι × ℕ => if l.1 = i then F l else 0 := by
      intro i
      have hinj : Function.Injective fun s : ℕ => (i, s) := fun s s' h => congrArg Prod.snd h
      refine (hinj.summable_iff ?_).1 ?_
      · rintro ⟨j, s⟩ hj
        refine ite_eq_right fun h => hj ⟨s, ?_⟩
        have h' : j = i := h
        rw [h']
      · refine (hF i).congr fun s => ?_
        simp
    refine (summable_sum (s := Finset.univ) fun i _ => h2 i).congr fun l => ?_
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  rw [h1.tsum_prod' hF, tsum_fintype]

end PCMMassGap
