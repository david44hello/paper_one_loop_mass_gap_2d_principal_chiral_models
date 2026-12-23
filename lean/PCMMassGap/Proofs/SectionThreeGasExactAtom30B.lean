-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactMat30B
public import PCMMassGap.Proofs.SectionThreeGasExactList30B
import Mathlib

/-!
# Section 3, the gas of one step: transport of the values of the letters

`exa_Sim.at` carries an atom along a local similarity. The value of a letter does not change, if the data agree
near the sites that it reads (`exa_Sim.exa_atomVal`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

namespace exa_Sim

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m m' : ℕ} [NeZero m] [NeZero m'] (S : exa_Sim 𝒟 m m')

/-! ### 1. The map of the atoms -/

/-- Image of the origin of a vertex. -/
noncomputable def idx : StepModel.VacIdx m 𝒟.L → StepModel.VacIdx m' 𝒟.L :=
  Sum.map (Sum.map S.fr S.ob) (Sum.map S.cr (Sum.map (Sum.map S.fr S.ob) (Sum.map S.F S.F)))

/-- Turned lattice support, cut to the size of the torus. -/
noncomputable def _root_.PCMMassGap.exa_latSub (s : Fin 8) {n : ℕ} (n' : ℕ) (X : LatSub n) : LatSub n' :=
  ⟨X.1.image (squareSym s) ∩ latticeBall n', Finset.mem_powerset.2 Finset.inter_subset_right⟩

/-- Turned lattice inventory, cut to the size of the torus. -/
noncomputable def _root_.PCMMassGap.exa_latInv (s : Fin 8) {n : ℕ} (n' : ℕ) (D : LatInv n) : LatInv n' :=
  ⟨D.1.image (squareBond s) ∩ (latticeBall n' ×ˢ (Finset.univ : Finset Bool)),
    Finset.mem_powerset.2 Finset.inter_subset_right⟩

/-- The same number as an element of another `Fin`. -/
def _root_.PCMMassGap.exa_fin {n : ℕ} (n' : ℕ) [NeZero n'] (k : Fin n) : Fin n' :=
  ⟨k.1 % n', Nat.mod_lt _ (NeZero.pos n')⟩

/-- Image of an atom. -/
noncomputable def «at» : Atom m 𝒟.L → Atom m' 𝒟.L
  | .seed s₀ => .seed (S.sd s₀)
  | .vac i => .vac (S.idx i)
  | .defect E => .defect (S.cr E)
  | .inTail f J far => .inTail (S.fr f) (J.image S.F) far
  | .outTail E J far => .outTail (S.cr E) (J.image S.C) far
  | .theta x => .theta (S.F x)
  | .oldB x X k => .oldB (S.F x) (exa_latSub S.s (m' * 𝒟.L) X) (exa_fin (m' * 𝒟.L) k)
  | .oldW x X => .oldW (S.F x) (X.image S.F)
  | .lin x => .lin (S.F x)
  | .quad J => .quad (J.image S.F)
  | .det J => .det (J.image S.F)
  | .edge e => .edge (S.bF e)
  | .noise Y => .noise (S.C Y)
  | .chart x => .chart (S.F x)
  | .covB x X D k g => .covB (S.F x) (exa_latSub S.s (m' * 𝒟.L) X) (exa_latInv S.s (m' * 𝒟.L) D)
      (exa_fin (m' * 𝒟.L) k) (vac_mul g (vac_inv S.s))
  | .covW X D => .covW (X.image S.F) (D.image S.bF)

/-- The label of an old bulk term fits into both tori and keeps its class. -/
structure LabelOk (x : TorusSite (m * 𝒟.L)) (X : Finset LatticeSite) (k : ℕ) : Prop where
  fits : S.Fits x X
  ball : X.image (squareSym S.s) ⊆ latticeBall (m' * 𝒟.L)
  lt : k < m' * 𝒟.L
  short : IsShort (m' * 𝒟.L) 𝒟.R k ↔ IsShort (m * 𝒟.L) 𝒟.R k

/-- What has to be known about an atom in addition to the similarity: the kernels of the tails and the old
labels have to be carried along. -/
def Ok : Atom m 𝒟.L → Prop
  | .inTail f J far => ∀ y, fineTurn m 𝒟.L f.1 y ∈ J →
      (𝒟.tailModels m' far).1.kerX m' (S.fr f).2 (S.rF f.1 y) = (𝒟.tailModels m far).1.kerX m f.2 y ∧
      (𝒟.tailModels m' far).2.kerX m' (S.fr f).2 (S.rF f.1 y) = (𝒟.tailModels m far).2.kerX m f.2 y
  | .outTail E J far => ∀ y, coarseTurn m E.1 y ∈ J →
      (𝒟.tailModels m' far).1.kerX' m' (S.cr E).2 (S.rC E.1 y) = (𝒟.tailModels m far).1.kerX' m E.2 y ∧
      (𝒟.tailModels m' far).2.kerX' m' (S.cr E).2 (S.rC E.1 y) = (𝒟.tailModels m far).2.kerX' m E.2 y
  | .oldB x X k => S.LabelOk x X.1 k
  | .oldW x X => ∀ k q q', (∀ y ∈ X, q' (S.F y) = q y) →
      𝒟.S.err.wind (m' * 𝒟.L) (S.F x) (X.image S.F) k q' = 𝒟.S.err.wind (m * 𝒟.L) x X k q
  | .covB x X D k _ => S.LabelOk x X.1 k ∧
      D.1.image (squareBond S.s) ⊆ latticeBall (m' * 𝒟.L) ×ˢ (Finset.univ : Finset Bool)
  | .covW X D => ∀ k q q', (∀ y ∈ X, q' (S.F y) = q y) →
      𝒟.S.cov.wind (m' * 𝒟.L) (X.image S.F) (D.image S.bF) k q' = 𝒟.S.cov.wind (m * 𝒟.L) X D k q
  | _ => True

/-- Exact properties of the lists and of the old labels that the turns need. -/
structure _root_.PCMMassGap.exa_Inv (𝒟 : GasData M σ) : Prop where
  lists : 𝒟.lists.IsInvariant 𝒟.T
  err_loc : ∀ X k, DependsOnSites X (𝒟.S.err.bulk X k)
  err_sq : ∀ X k (g : Fin 8) q,
    𝒟.S.err.bulk (X.image (squareSym g)) k q = 𝒟.S.err.bulk X k fun x => q (squareSym g x)
  cov_loc : ∀ X D k, DependsOnSites X (𝒟.S.cov.bulk X D k)
  cov_sq : ∀ X D k (g : Fin 8) q, 𝒟.S.cov.bulk (X.image (squareSym g)) (D.image (squareBond g)) k q =
    𝒟.S.cov.bulk X D k fun x => q (squareSym g x)

variable {S}

lemma exa_latSub_val {x : TorusSite (m * 𝒟.L)} {X : LatSub (m * 𝒟.L)} {k : ℕ} (h : S.LabelOk x X.1 k) :
    (exa_latSub S.s (m' * 𝒟.L) X).1 = X.1.image (squareSym S.s) := Finset.inter_eq_left.2 h.ball

lemma exa_fin_val {x : TorusSite (m * 𝒟.L)} {X : Finset LatticeSite} {k : Fin (m * 𝒟.L)} (h : S.LabelOk x X k) :
    (exa_fin (m' * 𝒟.L) k).1 = k.1 := Nat.mod_eq_of_lt h.lt

/-! ### 2. Vertices -/

section Vertex

variable {V : TorusConfig M m} {V' : TorusConfig M m'} {q : TorusConfig M (m * 𝒟.L)} {q' : TorusConfig M (m' * 𝒟.L)}
  {ξ μ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ} {ξ' μ' : TorusSite (m' * 𝒟.L) → Fin M.dim → ℝ}
  (hinv : exa_Inv 𝒟) (hwt : ∀ (g : Fin 8) (p : Fin 𝒟.L × Fin 𝒟.L), 𝒟.spec.b_wt (vac_blk g p) = 𝒟.spec.b_wt p)
  (hV : S.AgC 0 V V') (hq : S.AgF 6 q q') (hξ : S.AgF 6 ξ ξ') (hμ : S.AgF 6 μ μ')

include hwt hV hq in
lemma exa_uTerm {E : CoarseRow m} (hE : S.In 7 (coarseTurn m E.1 E.2.2)) :
    𝒟.b * frobInner (𝒟.model.coarseStack m' V' (S.cr E)) (∑ Y : TorusSite m', (𝒟.model.kerMc m' Y (S.cr E).2 : ℂ) •
        (((StepModel.rowWeight : ℝ) : ℂ) • 𝒟.model.projError m' q' (coarseTurn m' (S.cr E).1 Y))) =
      𝒟.b * frobInner (𝒟.model.coarseStack m V E) (∑ Y : TorusSite m, (𝒟.model.kerMc m Y E.2 : ℂ) •
        (((StepModel.rowWeight : ℝ) : ℂ) • 𝒟.model.projError m q (coarseTurn m E.1 Y))) := by
  rw [S.exa_coarseStack hV E (S.exa_mono (by omega) hE)]
  congr 2
  refine S.exa_sum_kerMc_col (g := E.1) (j := 6) hE (fun c Y => (c : ℂ) •
      (((StepModel.rowWeight : ℝ) : ℂ) • 𝒟.model.projError m q (coarseTurn m E.1 Y)))
    (fun c Y => (c : ℂ) • (((StepModel.rowWeight : ℝ) : ℂ) • 𝒟.model.projError m' q' (coarseTurn m' (S.cr E).1 Y)))
    (by simp) (by simp) fun c Y hY => ?_
  have h1 : coarseTurn m' (S.cr E).1 (S.rC E.1 Y) = S.C (coarseTurn m E.1 Y) := S.exa_turn_rC _ _
  rw [h1, S.exa_projError hwt hq _ hY]

include hinv hwt hV hq hξ hμ in
lemma exa_vertexAt (i : StepModel.VacIdx m 𝒟.L) (hi : S.In 8 (StepModel.vacAnchor m i)) :
    𝒟.vertexAt m' V' μ' ξ' q' (S.idx i) = 𝒟.vertexAt m V μ ξ q i := by
  have hcor : ∀ Y : TorusSite m, blockOfFine m 𝒟.L (blockCorner m 𝒟.L Y) = Y := fun Y => vac_blockOf_corner Y
  have hlin : ∀ {ξ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ} {ξ'}, S.AgF 6 ξ ξ' →
      ∀ f : FineRow m 𝒟.L, S.D 7 (fineTurn m 𝒟.L f.1 f.2.2) →
      𝒟.model.linF m' ξ' (S.fr f) = 𝒟.model.linF m ξ f := fun hξ f hf => exa_linRow hξ (.inl f) hf
  have hlinO : ∀ {ξ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ} {ξ'}, S.AgF 6 ξ ξ' →
      ∀ o : ObsRow m, S.In 7 (coarseTurn m o.1 o.2) →
      StepModel.linO (M := M) (L := 𝒟.L) m' ξ' (S.ob o) = StepModel.linO (M := M) (L := 𝒟.L) m ξ o :=
    fun hξ o ho => exa_linRow hξ (.inr o) ho
  rcases i with ((f | o) | E | (f | o) | x | x)
  · have h0 : S.D 8 (fineTurn m 𝒟.L f.1 f.2.2) := hi
    change 𝒟.b / 2 * (frobNormSq (𝒟.model.resF m' V' q' (S.fr f)) -
      ∑ a, (𝒟.model.linF m' ξ' (S.fr f) a + 𝒟.model.affF m' V' (S.fr f) a) ^ 2) = _
    rw [S.exa_resF (hV.mono (by omega)) hq f h0, hlin hξ f (S.exa_Dmono (by omega) h0),
      S.exa_affF hV f (S.exa_Dmono (by omega) h0)]
    rfl
  · have h0 : S.In 8 (coarseTurn m o.1 o.2) := by rw [← hcor (coarseTurn m o.1 o.2)]; exact hi
    change 𝒟.b / 2 * (frobNormSq (𝒟.model.resO m' V' q' (S.ob o)) -
      ∑ a, (StepModel.linO (M := M) (L := 𝒟.L) m' ξ' (S.ob o) a + 𝒟.model.affO m' V' (S.ob o) a) ^ 2) = _
    rw [S.exa_resO hwt (hV.mono (by omega)) hq o h0, hlinO hξ o (S.exa_mono (by omega) h0),
      S.exa_affO hwt hV o (S.exa_mono (by omega) h0)]
    rfl
  · have h0 : S.In 8 (coarseTurn m E.1 E.2.2) := by rw [← hcor (coarseTurn m E.1 E.2.2)]; exact hi
    exact exa_uTerm hwt hV hq (S.exa_mono (by omega) h0)
  · have h0 : S.D 8 (fineTurn m 𝒟.L f.1 f.2.2) := hi
    change 𝒟.b / 2 * ∑ a, (𝒟.model.linF m' μ' (S.fr f) a + 𝒟.model.affF m' V' (S.fr f) a) ^ 2 = _
    rw [hlin hμ f (S.exa_Dmono (by omega) h0), S.exa_affF hV f (S.exa_Dmono (by omega) h0)]
    rfl
  · have h0 : S.In 8 (coarseTurn m o.1 o.2) := by rw [← hcor (coarseTurn m o.1 o.2)]; exact hi
    change 𝒟.b / 2 * ∑ a, (StepModel.linO (M := M) (L := 𝒟.L) m' μ' (S.ob o) a + 𝒟.model.affO m' V' (S.ob o) a) ^ 2 = _
    rw [hlinO hμ o (S.exa_mono (by omega) h0), S.exa_affO hwt hV o (S.exa_mono (by omega) h0)]
    rfl
  · have h0 : S.D 8 x := hi
    exact exa_lists hinv.lists hq (S.exa_Dmono (by omega) h0) fun u hu => hu
  · have h0 : S.D 8 x := hi
    change -Real.log (dexpBasisMat 𝒟.T (∑ a, (ξ' (S.F x) a : ℂ) • 𝒟.T a) 1).det = _
    rw [hξ x (S.exa_Dmono (by omega) h0)]
    rfl

include hwt hV hq in
lemma exa_defectAt {τ τ' : ℝ} (hT : S.TauAg τ τ' V V') {tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L}
    {tag' : TorusSite m' → Fin 𝒟.L × Fin 𝒟.L} (ht : S.AgT tag tag') {E : CoarseRow m}
    (hE : S.In 8 (coarseTurn m E.1 E.2.2)) :
    𝒟.defectAt m' τ' V' q' tag' (S.cr E) = 𝒟.defectAt m τ V q tag E := by
  unfold GasData.defectAt
  rw [exa_uTerm hwt hV hq (S.exa_mono (by omega) hE), hT.rowC _ E (S.exa_mono (by omega) hE),
    exa_rowU hV hT hwt ht hq E hE, exa_rowN hT E (S.exa_mono (by omega) hE)]

end Vertex

/-! ### 3. Regions, gates and tails -/

lemma exa_fball {j : ℕ} {x : TorusSite (m * 𝒟.L)} (hx : S.D (j + 1) x) {r : ℕ} (hr : r ≤ 40 * 𝒟.R) :
    𝒟.fball m' (S.F x) r = (𝒟.fball m x r).image S.F := by
  ext y'
  simp only [GasData.fball, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro h
    obtain ⟨y, hy, rfl, hd⟩ := S.exa_surjD hx (h.trans hr)
    exact ⟨y, hd.trans_le h, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    rwa [S.distF (S.exa_mono (Nat.zero_le _) hx) (S.exa_mono (Nat.zero_le _) (S.exa_stepD hx (hy.trans hr)))]

lemma exa_blockBall_D {j : ℕ} {Y : TorusSite m} (hY : S.In (j + 1) Y) {r : ℕ} (hr : r ≤ 40 * 𝒟.R) :
    ∀ x ∈ 𝒟.blockBall m Y r, S.D j x := by
  intro x hx
  obtain ⟨z, hz, hd⟩ := (Finset.mem_filter.1 hx).2
  exact S.exa_stepD (x := z) (by unfold D; rwa [hz]) (hd.trans hr)

lemma exa_blockBall {j : ℕ} {Y : TorusSite m} (hY : S.In (j + 1) Y) {r : ℕ} (hr : r ≤ 40 * 𝒟.R) :
    𝒟.blockBall m' (S.C Y) r = (𝒟.blockBall m Y r).image S.F := by
  ext x'
  rw [Finset.mem_image]
  constructor
  · intro h
    obtain ⟨z', hz', hd⟩ := (Finset.mem_filter.1 h).2
    obtain ⟨z, hz, rfl⟩ := S.exa_surjB (S.exa_mono (Nat.zero_le _) hY) hz'
    have hzD : S.D (j + 1) z := by unfold D; rwa [hz]
    obtain ⟨x, hx, rfl, hd'⟩ := S.exa_surjD hzD (hd.trans hr)
    exact ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, z, hz, hd'.trans_le hd⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hxD := exa_blockBall_D hY hr x hx
    obtain ⟨z, hz, hd⟩ := (Finset.mem_filter.1 hx).2
    have hzD : S.D 0 z := by unfold D; rw [hz]; exact S.exa_mono (Nat.zero_le _) hY
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, S.F z, by rw [S.exa_blk hzD, hz], ?_⟩
    rwa [S.distF hzD (S.exa_mono (Nat.zero_le _) hxD)]

variable {P : Finset (Seed m 𝒟.L)} {P' : Finset (Seed m' 𝒟.L)} (hP : S.AgP P P')
  {q : TorusConfig M (m * 𝒟.L)} {q' : TorusConfig M (m' * 𝒟.L)}

include hP in
lemma exa_inSeed {e : TorusBond (m * 𝒟.L)} (he : S.D 1 e.1) : 𝒟.inSeed m' P' (S.bF e) ↔ 𝒟.inSeed m P e :=
  hP (.inl e) e.1 (Finset.mem_insert_self _ _) he

lemma exa_bF_fits {x : TorusSite (m * 𝒟.L)} {X : Finset LatticeSite} (hF : S.Fits x X) {e : LatticeBond}
    (he : e.1 ∈ X) : S.bF (x + projTorus (m * 𝒟.L) e.1, e.2) =
      (S.F x + projTorus (m' * 𝒟.L) (squareBond S.s e).1, (squareBond S.s e).2) := by
  unfold bF exa_bond
  rw [exa_squareBond S.s e]
  simp only
  rw [hF _ he, add_assoc]
  congr 2
  refine Prod.ext ?_ ?_ <;> simp [projTorus, latAdd]

include hP in
/-- The mask of an old bulk label. -/
lemma exa_latGate {j : ℕ} (hj : 1 ≤ j) (hq : S.AgF j q q') {x : TorusSite (m * 𝒟.L)} {X : Finset LatticeSite}
    (hF : S.Fits x X) (hX : ∀ z ∈ X, S.D j (x + projTorus (m * 𝒟.L) z)) :
    𝒟.latGate m' P' q' (S.F x) (X.image (squareSym S.s)) = 𝒟.latGate m P q x X := by
  have hcfg := exa_anch_fits hq hF hX
  unfold GasData.latGate
  refine if_congr ?_ (if_congr ?_ rfl rfl) ?_
  · constructor
    · rintro ⟨e', h1, h2, h3⟩
      obtain ⟨e, rfl⟩ := exa_squareBond_surj S.s e'
      have h4 := (exa_inside_square S.s X e).1 ⟨h1, h2⟩
      rw [← exa_bF_fits hF h4.1, exa_inSeed hP (e := (x + projTorus (m * 𝒟.L) e.1, e.2))
        (S.exa_Dmono hj (hX _ h4.1))] at h3
      exact ⟨e, h4.1, h4.2, h3⟩
    · rintro ⟨e, h1, h2, h3⟩
      have h4 := (exa_inside_square S.s X e).2 ⟨h1, h2⟩
      refine ⟨squareBond S.s e, h4.1, h4.2, ?_⟩
      rwa [← exa_bF_fits hF h1, exa_inSeed hP (e := (x + projTorus (m * 𝒟.L) e.1, e.2))
        (S.exa_Dmono hj (hX _ h1))]
  · rw [goodOn_square]
    exact exa_goodOn_congr hcfg
  · rw [exa_latCut_square]
    exact exa_latCut_congr hcfg

lemma exa_chord_bF {j : ℕ} (hq : S.AgF j q q') {e : TorusBond (m * 𝒟.L)} (h1 : S.D j (bondEnd1 e))
    (h2 : S.D j (bondEnd2 e)) : torusBondChord M (m' * 𝒟.L) q' (S.bF e) = torusBondChord M (m * 𝒟.L) q e := by
  have h3 := S.exa_bF_ends (S.exa_mono (Nat.zero_le _) h1) (S.exa_mono (Nat.zero_le _) h2)
  rw [exa_chord, exa_chord, ← hq _ h1, ← hq _ h2]
  have key : ∀ {A : Type} (a b c d : A), ({a, b} : Set A) = {c, d} → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    intro A a b c d h
    exact Set.pair_eq_pair_iff.1 h
  have h4 : ({bondEnd1 (S.bF e), bondEnd2 (S.bF e)} : Set (TorusSite (m' * 𝒟.L))) =
      {S.F (bondEnd1 e), S.F (bondEnd2 e)} := by
    rw [← Finset.coe_pair, ← Finset.coe_pair, h3]
  rcases key _ _ _ _ h4 with ⟨h5, h6⟩ | ⟨h5, h6⟩
  · rw [h5, h6]
  · rw [h5, h6]; exact chordDist_comm_cov M _ _

lemma exa_bF_inj {e f : TorusBond (m * 𝒟.L)} (he : S.D 0 e.1) (hf : S.D 0 f.1) (h : S.bF e = S.bF f) : e = f := by
  have h2 := exa_bond_inj S.s e.2 f.2 (show (S.bF e).2 = (S.bF f).2 by rw [h])
  have h3 : S.F e.1 = S.F f.1 := by
    have h4 := congrArg Prod.fst h
    simp only [bF, exa_bond, h2] at h4
    exact add_right_cancel h4
  exact Prod.ext (S.injF he hf h3) h2

/-- Bonds inside an image are the images of the bonds inside. -/
lemma exa_inside {X : Finset (TorusSite (m * 𝒟.L))} (hX : ∀ x ∈ X, S.D 2 x) {e : TorusBond (m * 𝒟.L)}
    (h1 : S.D 0 (bondEnd1 e)) (h2 : S.D 0 (bondEnd2 e)) :
    (bondEnd1 (S.bF e) ∈ X.image S.F ∧ bondEnd2 (S.bF e) ∈ X.image S.F) ↔ (bondEnd1 e ∈ X ∧ bondEnd2 e ∈ X) := by
  have hX0 : ∀ x ∈ X, S.D 0 x := fun x hx => S.exa_Dmono (by omega) (hX x hx)
  have h3 := S.exa_bF_ends h1 h2
  have hsub : ∀ {A : Type} [DecidableEq A] (a b : A) (s : Finset A), ({a, b} : Finset A) ⊆ s ↔ a ∈ s ∧ b ∈ s := by
    intro A _ a b s; simp [Finset.insert_subset_iff]
  rw [← hsub, h3, hsub, exa_mem_img hX0 h1, exa_mem_img hX0 h2]

lemma exa_inside_surj {X : Finset (TorusSite (m * 𝒟.L))} (hX : ∀ x ∈ X, S.D 2 x) {e' : TorusBond (m' * 𝒟.L)}
    (h1 : bondEnd1 e' ∈ X.image S.F) (h2 : bondEnd2 e' ∈ X.image S.F) :
    ∃ e, S.bF e = e' ∧ bondEnd1 e ∈ X ∧ bondEnd2 e ∈ X := by
  obtain ⟨z, hz, hz'⟩ := Finset.mem_image.1 h1
  obtain ⟨e, he, hze⟩ := S.exa_bF_surj (k := 1) (hX z hz) (e' := e') (by rw [hz']; exact Finset.mem_insert_self _ _) le_rfl
  have h3 := S.exa_ends_D (k := 0) (S.exa_Dmono (by omega) (hX z hz)) hze
  refine ⟨e, he, (exa_inside hX h3.1 h3.2).1 ?_⟩
  rw [he]; exact ⟨h1, h2⟩

include hP in
/-- The mask of a winding label. -/
lemma exa_torGate {j : ℕ} (hj : 2 ≤ j) (hq : S.AgF j q q') {X : Finset (TorusSite (m * 𝒟.L))} (hX : ∀ x ∈ X, S.D j x) :
    𝒟.torGate m' P' q' (X.image S.F) = 𝒟.torGate m P q X := by
  have hX2 : ∀ x ∈ X, S.D 2 x := fun x hx => S.exa_Dmono hj (hX x hx)
  have hX0 : ∀ x ∈ X, S.D 0 x := fun x hx => S.exa_Dmono (by omega) (hX x hx)
  unfold GasData.torGate
  refine if_congr ?_ (if_congr ?_ rfl rfl) ?_
  · constructor
    · rintro ⟨e', h1, h2, h3⟩
      obtain ⟨e, rfl, h4, h5⟩ := exa_inside_surj hX2 h1 h2
      exact ⟨e, h4, h5, (exa_inSeed hP (S.exa_Dmono (by omega) (hX2 _ h4))).1 h3⟩
    · rintro ⟨e, h1, h2, h3⟩
      have h4 := (exa_inside hX2 (hX0 _ h1) (hX0 _ h2)).2 ⟨h1, h2⟩
      exact ⟨S.bF e, h4.1, h4.2, (exa_inSeed hP (S.exa_Dmono (by omega) (hX2 _ h1))).2 h3⟩
  · constructor
    · intro h e h1 h2
      have h4 := (exa_inside hX2 (hX0 _ h1) (hX0 _ h2)).2 ⟨h1, h2⟩
      rw [← exa_chord_bF hq (hX _ h1) (hX _ h2)]
      exact h _ h4.1 h4.2
    · intro h e' h1 h2
      obtain ⟨e, rfl, h4, h5⟩ := exa_inside_surj hX2 h1 h2
      rw [exa_chord_bF hq (hX _ h4) (hX _ h5)]
      exact h _ h4 h5
  · unfold torCut
    symm
    refine Finset.prod_bij (fun e _ => S.bF e) (fun e he => ?_) (fun e he f hf h => ?_) (fun e' he' => ?_)
      (fun e he => ?_)
    · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 he
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (exa_inside hX2 (hX0 _ h1) (hX0 _ h2)).2 ⟨h1, h2⟩⟩
    · exact exa_bF_inj (hX0 _ (Finset.mem_filter.1 he).2.1) (hX0 _ (Finset.mem_filter.1 hf).2.1) h
    · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 he'
      obtain ⟨e, rfl, h4, h5⟩ := exa_inside_surj hX2 h1 h2
      exact ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, h4, h5⟩, rfl⟩
    · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 he
      rw [exa_chord_bF hq (hX _ h1) (hX _ h2)]

lemma _root_.PCMMassGap.exa_pair_mem {C : Type*} [DecidableEq C] {a b : C} {K : Finset C}
    (h : ({a, b} : Finset C) = K) : a ∈ K ∧ b ∈ K := by
  subst h; simp

/-- The part of a pair sum with prescribed sites. -/
lemma exa_pairPart {A : Type*} [Fintype A] {A' : Type*} [Fintype A'] {B B' : Type*} [DecidableEq B]
    [DecidableEq B'] (F : B → B') (r : A → A')
    (site : A → B) (site' : A' → B') (J : Finset B) (hF : ∀ a ∈ J, ∀ b ∈ J, F a = F b → a = b)
    (hr : ∀ y, site y ∈ J → site' (r y) = F (site y))
    (hinj : ∀ y z, site y ∈ J → site z ∈ J → r y = r z → y = z)
    (hsurj : ∀ y', site' y' ∈ J.image F → ∃ y, site y ∈ J ∧ r y = y') (g : A → A → ℝ) (g' : A' → A' → ℝ)
    (hg : ∀ y z, site y ∈ J → site z ∈ J → g' (r y) (r z) = g y z) :
    (∑ y, ∑ z, if ({site' y, site' z} : Finset B') = J.image F then g' y z else 0) =
      ∑ y, ∑ z, if ({site y, site z} : Finset B) = J then g y z else 0 := by

  have hiff : ∀ y z, site y ∈ J → site z ∈ J →
      (({site' (r y), site' (r z)} : Finset B') = J.image F ↔ ({site y, site z} : Finset B) = J) := by
    intro y z hy hz
    rw [hr y hy, hr z hz]
    have h1 : ({F (site y), F (site z)} : Finset B') = ({site y, site z} : Finset B).image F := by
      rw [Finset.image_insert, Finset.image_singleton]
    rw [h1]
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have hsub : ({site y, site z} : Finset B) ⊆ J := by simp [Finset.insert_subset_iff, hy, hz]
    refine Finset.Subset.antisymm hsub fun a ha => ?_
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.1 (h ▸ Finset.mem_image_of_mem F ha)
    rwa [← hF b (hsub hb) a ha hab]
  refine (exa_sum_tr (fun y => site y ∈ J) r _ _ (fun a b ha hb => hinj a b ha hb) (fun y hy => ?_)
    (fun y' hy' => ?_) (fun y hy => ?_)).symm
  · by_contra hn
    exact hy (Finset.sum_eq_zero fun z _ => ite_eq_right fun h => hn (exa_pair_mem h).1)
  · by_contra hn
    refine hy' (Finset.sum_eq_zero fun z _ => ite_eq_right fun h => hn ?_)
    exact hsurj _ (exa_pair_mem h).1
  · refine exa_sum_tr (fun y => site y ∈ J) r _ _ (fun a b ha hb => hinj a b ha hb) (fun z hz => ?_)
      (fun z' hz' => ?_) (fun z hz => ?_)
    · by_contra hn
      exact hz (ite_eq_right fun h => hn (exa_pair_mem h).2)
    · by_contra hn
      exact hz' (ite_eq_right fun h => hn (hsurj _ (exa_pair_mem h).2))
    · rw [hg y z hy hz]
      exact if_congr (hiff y z hy hz).symm rfl rfl

end exa_Sim

end PCMMassGap
