-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumLaw30B
public import PCMMassGap.Proofs.SectionThreeCommon30B
import Mathlib

/-!
# Section 3, the vacuum part: the smooth part under the turns of the square

* `vac_listsAt_sym`: invariant lists have invariant values.
* `StepModel.vac_vertex_turn`: a turn of the output spins and of the Gaussian field permutes the vertices.
* `StepModel.vac_letterOn`, `StepModel.vac_activityOn`: letters and activities with the angle cutoff on a
  prescribed set of fine sites.
* `StepModel.vac_reach`: the sites within distance `2 R` of the block of the anchor. This is the region used
  by `letter`, so `vacActivity` commutes with every turn (`StepModel.vac_activity_turn`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical

/-! ### 1. Lists -/

section Lists

variable {M : PCMGroupRep} (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)

lemma vac_sym_mul (s g : Fin 8) (x : LatticeSite) :
    squareSym s (squareSym g x) = squareSym (vac_mul s g) x := by
  simp only [vac_squareSym_eq, vac_act_mul]

lemma vac_sym_zero (g : Fin 8) : squareSym g (0, 0) = (0, 0) := by
  fin_cases g <;> simp [squareSym]

lemma vac_sym_norm (g : Fin 8) (x : LatticeSite) :
    |(squareSym g x).1| + |(squareSym g x).2| = |x.1| + |x.2| := by
  rcases x with ⟨a, b⟩
  fin_cases g <;> simp [squareSym, add_comm]

/-- A symmetry of `ℤ²` as a permutation. -/
def vac_symEquiv (g : Fin 8) : LatticeSite ≃ LatticeSite where
  toFun := squareSym g
  invFun := squareSym (vac_inv g)
  left_inv x := by rw [vac_sym_mul, vac_inv_mul, vac_squareSym_eq, vac_act_zero]
  right_inv x := by rw [vac_sym_mul, vac_mul_inv, vac_squareSym_eq, vac_act_zero]

lemma vac_relCoord_sym (q : LatticeSite → M.G) (g : Fin 8) (x : LatticeSite) (a : Fin M.dim) :
    relCoord M T (fun z => q (squareSym g z)) x a = relCoord M T q (squareSym g x) a := by
  unfold relCoord
  simp only [vac_sym_zero]

lemma vac_compS_sym (q : LatticeSite → M.G) (g : Fin 8) :
    compS M T (fun z => q (squareSym g z)) = compS M T q := by
  unfold compS
  congr 1
  simp only [vac_relCoord_sym]
  refine Finset.sum_equiv (vac_symEquiv g) (fun e => ?_) fun e _ => rfl
  change e ∈ unitSteps2D ↔ squareSym g e ∈ unitSteps2D
  rcases e with ⟨a, b⟩
  fin_cases g <;> simp only [squareSym, unitSteps2D, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] <;>
    omega

lemma vac_evalColor_sym {n : ℕ} {σ : ℝ} {c : ColorList M n σ} (hc : c.IsInvariant T) (mask : ℝ → Prop)
    (q : LatticeSite → M.G) (g : Fin 8) :
    evalColor T c mask (fun z => q (squareSym g z)) = evalColor T c mask q := by
  let e : (Fin n → Fin M.dim) × (Fin n → LatticeSite) ≃ (Fin n → Fin M.dim) × (Fin n → LatticeSite) :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.piCongrRight fun _ => vac_symEquiv g)
  unfold evalColor
  conv_rhs => rw [← e.tsum_eq]
  refine tsum_congr fun p => ?_
  have h1 : (e p).1 = p.1 := rfl
  have h2 : (e p).2 = fun i => squareSym g (p.2 i) := rfl
  have h3 : c.coeff (e p) = c.coeff p := hc.2 g p.2 p.1
  have h4 : pathParam (e p).2 = pathParam p.2 := by
    rw [h2]; unfold pathParam
    simp only [vac_sym_norm]
  rw [h3, h4, h1, h2]
  simp only [vac_relCoord_sym]

lemma vac_quadPacket_sym (q : LatticeSite → M.G) (g : Fin 8) (rs : LatticeSite × LatticeSite) :
    quadPacket M T (fun z => q (squareSym g z)) rs = quadPacket M T q rs := by
  unfold quadPacket
  rw [vac_compS_sym]
  congr 2
  simp only [vac_relCoord_sym, vac_sym_mul]
  exact (vac_mulEquiv g).sum_comp fun k => ∑ a,
    relCoord M T q (squareSym k rs.1) a * relCoord M T q (squareSym k rs.2) a

lemma vac_evalQuad_sym {σ : ℝ} (c : FullQuadCoeffSpace σ) (mask : ℝ → Prop) (q : LatticeSite → M.G)
    (g : Fin 8) : evalQuad T c mask (fun z => q (squareSym g z)) = evalQuad T c mask q := by
  unfold evalQuad
  simp only [vac_quadPacket_sym]

/-- The value of invariant lists at an anchor does not change under a symmetry of the square. -/
lemma vac_listsAt_sym {σ : ℝ} {P : CanonLists M σ} (hP : P.IsInvariant T) (b : ℝ) (mask : ℝ → Prop)
    (q : LatticeSite → M.G) (g : Fin 8) :
    listsAt T P b mask (fun z => q (squareSym g z)) = listsAt T P b mask q := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hP
  unfold listsAt
  rw [vac_evalColor_sym T h1, vac_evalColor_sym T h2, vac_evalColor_sym T h3, vac_evalColor_sym T h4,
    vac_evalColor_sym T h5, vac_evalQuad_sym, vac_evalQuad_sym]

end Lists

/-! ### 2. Connected sets -/

/-- Connectedness is carried along by a permutation of the labels that carries the supports. -/
lemma vac_connected_map {ι τ : Type*} [DecidableEq τ] (supp : ι → Finset τ) (e : ι ≃ ι) (φ : τ ≃ τ)
    (h : ∀ i, supp (e i) = (supp i).image φ) (A : Finset ι) :
    IsSuppConnected supp (A.map e.toEmbedding) ↔ IsSuppConnected supp A := by
  have hadj : ∀ i j, suppAdj supp (e i) (e j) ↔ suppAdj supp i j := by
    intro i j
    unfold suppAdj
    rw [h, h, Finset.disjoint_image φ.injective]
  have hmem : ∀ i, e i ∈ A.map e.toEmbedding ↔ i ∈ A := fun i => Finset.mem_map' e.toEmbedding
  constructor
  · intro hA u hu v hv
    have h1 := hA (e u) ((hmem u).mpr hu) (e v) ((hmem v).mpr hv)
    unfold InSetReach at h1 ⊢
    have h2 := Relation.ReflTransGen.lift (p := fun x y => x ∈ A ∧ y ∈ A ∧ suppAdj supp x y) e.symm
      (fun x y hxy => by
        obtain ⟨x', rfl⟩ := e.surjective x
        obtain ⟨y', rfl⟩ := e.surjective y
        simp only [Function.onFun, Equiv.symm_apply_apply]
        exact ⟨(hmem _).mp hxy.1, (hmem _).mp hxy.2.1, (hadj _ _).mp hxy.2.2⟩) _ _ h1
    simpa only [Function.onFun, Equiv.symm_apply_apply] using h2
  · intro hA u hu v hv
    obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
    exact Relation.ReflTransGen.lift (p := fun x y => x ∈ A.map e.toEmbedding ∧ y ∈ A.map e.toEmbedding ∧
      suppAdj supp x y) e (fun x y hxy =>
        ⟨(hmem _).mpr hxy.1, (hmem _).mpr hxy.2.1, (hadj _ _).mpr hxy.2.2⟩) _ _ (hA u' hu' v' hv')

/-! ### 3. The vertices -/

namespace StepModel

section Turns

variable (m L : ℕ) [NeZero m] [NeZero L]

lemma vac_fine_mul (s g : Fin 8) (x : TorusSite (m * L)) :
    fineTurn m L s (fineTurn m L g x) = fineTurn m L (vac_mul s g) x := vac_act_mul _ s g x

lemma vac_coarse_mul (s g : Fin 8) (x : TorusSite m) :
    coarseTurn m s (coarseTurn m g x) = coarseTurn m (vac_mul s g) x := vac_act_mul _ s g x

/-- A turn permutes the origins of the vertices. -/
def vac_idx (s : Fin 8) : VacIdx m L ≃ VacIdx m L :=
  Equiv.sumCongr
    (Equiv.sumCongr (Equiv.prodCongr (vac_mulEquiv s) (Equiv.refl _))
      (Equiv.prodCongr (vac_mulEquiv s) (Equiv.refl _)))
    (Equiv.sumCongr (Equiv.prodCongr (vac_mulEquiv s) (Equiv.refl _))
      (Equiv.sumCongr
        (Equiv.sumCongr (Equiv.prodCongr (vac_mulEquiv s) (Equiv.refl _))
          (Equiv.prodCongr (vac_mulEquiv s) (Equiv.refl _)))
        (Equiv.sumCongr (vac_turn ((L - 1 : ℕ) : ZMod (m * L)) s)
          (vac_turn ((L - 1 : ℕ) : ZMod (m * L)) s))))

/-- A turn permutes the coordinates of the Gaussian field. -/
def vac_coord (d : ℕ) (s : Fin 8) : TorusSite (m * L) × Fin d ≃ TorusSite (m * L) × Fin d :=
  Equiv.prodCongr (vac_turn ((L - 1 : ℕ) : ZMod (m * L)) s) (Equiv.refl _)

lemma vac_anchor_turn (s : Fin 8) (i : VacIdx m L) :
    vacAnchor m (vac_idx m L s i) = coarseTurn m s (vacAnchor m i) := by
  unfold vacAnchor
  rcases i with ((f | o) | E | (f | o) | x | x)
  · change blockOfFine m L (fineTurn m L (vac_mul s f.1) f.2.2) = _
    rw [← vac_fine_mul, vac_blockOf_turn]; rfl
  · change blockOfFine m L (blockCorner m L (coarseTurn m (vac_mul s o.1) o.2)) = _
    rw [← vac_coarse_mul, vac_blockOf_corner]
    exact congrArg _ (vac_blockOf_corner _).symm
  · change blockOfFine m L (blockCorner m L (coarseTurn m (vac_mul s E.1) E.2.2)) = _
    rw [← vac_coarse_mul, vac_blockOf_corner]
    exact congrArg _ (vac_blockOf_corner _).symm
  · change blockOfFine m L (fineTurn m L (vac_mul s f.1) f.2.2) = _
    rw [← vac_fine_mul, vac_blockOf_turn]; rfl
  · change blockOfFine m L (blockCorner m L (coarseTurn m (vac_mul s o.1) o.2)) = _
    rw [← vac_coarse_mul, vac_blockOf_corner]
    exact congrArg _ (vac_blockOf_corner _).symm
  · exact vac_blockOf_turn s x
  · exact vac_blockOf_turn s x

lemma vac_supp_turn (R' : ℕ) (s : Fin 8) (i : VacIdx m L) :
    letterSupp (L := L) m R' (vac_idx m L s i) =
      (letterSupp (L := L) m R' i).image (vac_turn (0 : ZMod m) s) := by
  ext Y
  obtain ⟨Y', rfl⟩ := (vac_turn (0 : ZMod m) s).surjective Y
  rw [(vac_turn (0 : ZMod m) s).injective.mem_finset_image]
  simp only [letterSupp, Finset.mem_filter, Finset.mem_univ, true_and, vac_anchor_turn]
  exact iff_of_eq (congrArg (· ≤ R') (vac_torusSiteDist_turn (0 : ZMod m) s _ _))

end Turns

variable {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ) (m : ℕ) [NeZero m]

/-- What the turns need from a step: weights of the block average, covariance and lists are invariant. The
other kernels may be arbitrary, because all rows are read on turned fields. -/
structure VacSym : Prop where
  big : 6 ≤ L
  wt : ∀ (g : Fin 8) (p : Fin L × Fin L), 𝒮.spec.b_wt (vac_blk g p) = 𝒮.spec.b_wt p
  cov : ∀ (g : Fin 8) (x y : TorusSite (m * L)),
    𝒮.cov m (fineTurn m L g x) (fineTurn m L g y) = 𝒮.cov m x y
  lists : 𝒮.lists.IsInvariant 𝒮.T

/-- The step with numerical kernels has this property. -/
lemma vac_shortModel_sym (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (δ : ℝ) (hδ : 0 < δ)
    (hδ_le : δ ≤ generalTubeMaxRadius M hM / 2) (h : ℕ) (lists : CanonLists M σ)
    (hl : lists.IsInvariant T) (R : ℕ) :
    (shortModel T fam (groupSpec M hM L hL δ hδ hδ_le) h lists R).VacSym m where
  big := hL
  wt g p := vac_weight_blk L g p
  cov g x y := by
    simp only [shortModel, dite_eq_right (NeZero.ne m)]
    exact vac_windowCov_turn hL fam h m R g x y
  lists := hl

section Rows

variable (s : Fin 8) (V : TorusConfig M m) (q : TorusConfig M (m * L))

lemma vac_coarseStack_turn (E : CoarseRow m) :
    𝒮.coarseStack m (fun x => V (coarseTurn m s x)) E = 𝒮.coarseStack m V (vac_mul s E.1, E.2) := by
  unfold coarseStack
  simp only [vac_coarse_mul]

lemma vac_fineStack_turn (f : FineRow m L) :
    𝒮.fineStack m (fun x => q (fineTurn m L s x)) f = 𝒮.fineStack m q (vac_mul s f.1, f.2) := by
  unfold fineStack
  simp only [vac_fine_mul]

lemma vac_nuOf_turn (f : FineRow m L) :
    𝒮.nuOf m (𝒮.coarseStack m fun x => V (coarseTurn m s x)) f =
      𝒮.nuOf m (𝒮.coarseStack m V) (vac_mul s f.1, f.2) := by
  unfold nuOf
  simp only [vac_coarseStack_turn]

lemma vac_wOf_turn (o : ObsRow m) :
    𝒮.wOf m (𝒮.coarseStack m fun x => V (coarseTurn m s x)) o =
      𝒮.wOf m (𝒮.coarseStack m V) (vac_mul s o.1, o.2) := by
  unfold wOf
  simp only [vac_coarseStack_turn]

lemma vac_refF_turn (f : FineRow m L) :
    coarseTurn m s (refF m f) = refF m (vac_mul s f.1, f.2) := by
  unfold refF
  rw [← vac_blockOf_turn, vac_fine_mul]

lemma vac_resF_turn (f : FineRow m L) :
    𝒮.resF m (fun x => V (coarseTurn m s x)) (fun x => q (fineTurn m L s x)) f =
      𝒮.resF m V q (vac_mul s f.1, f.2) := by
  unfold resF
  rw [vac_fineStack_turn, vac_nuOf_turn]
  simp only [vac_refF_turn]

lemma vac_baseCfg_turn :
    baseCfg (L := L) m (fun x => V (coarseTurn m s x)) = fun x => baseCfg m V (fineTurn m L s x) := by
  funext x
  simp only [baseCfg, vac_blockOf_turn]

variable (hS : 𝒮.VacSym m)
include hS

lemma vac_blockMean_turn (Y : TorusSite m) :
    𝒮.blockMean m (fun x => q (fineTurn m L s x)) Y = 𝒮.blockMean m q (coarseTurn m s Y) := by
  unfold blockMean blockMatrixMean
  rw [← (vac_blk (L := L) s).sum_comp fun p => (𝒮.spec.b_wt p : ℂ) •
    M.ρ (readTorusBlock m L (coarseTurn m s Y) q p)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hS.wt]
  exact congrArg (fun z => (𝒮.spec.b_wt p : ℂ) • M.ρ (q z)) (vac_fineTurn_pt s Y p)

lemma vac_projError_turn (Y : TorusSite m) :
    𝒮.projError m (fun x => q (fineTurn m L s x)) Y = 𝒮.projError m q (coarseTurn m s Y) := by
  unfold projError
  rw [𝒮.vac_blockMean_turn m s q hS]

lemma vac_resO_turn (o : ObsRow m) :
    𝒮.resO m (fun x => V (coarseTurn m s x)) (fun x => q (fineTurn m L s x)) o =
      𝒮.resO m V q (vac_mul s o.1, o.2) := by
  unfold resO
  rw [𝒮.vac_blockMean_turn m s q hS, vac_wOf_turn]
  simp only [vac_coarse_mul]

lemma vac_affF_turn (f : FineRow m L) (a : Fin M.dim) :
    𝒮.affF m (fun x => V (coarseTurn m s x)) f a = 𝒮.affF m V (vac_mul s f.1, f.2) a := by
  unfold affF
  rw [vac_baseCfg_turn, vac_resF_turn]

lemma vac_affO_turn (o : ObsRow m) (a : Fin M.dim) :
    𝒮.affO m (fun x => V (coarseTurn m s x)) o a = 𝒮.affO m V (vac_mul s o.1, o.2) a := by
  unfold affO
  rw [vac_baseCfg_turn, 𝒮.vac_resO_turn m s V _ hS]

lemma vac_affGrad_turn (x : TorusSite (m * L)) (a : Fin M.dim) :
    𝒮.affGrad m (fun x => V (coarseTurn m s x)) x a = 𝒮.affGrad m V (fineTurn m L s x) a := by
  have hinj : ∀ u v : TorusSite (m * L), fineTurn m L s u = fineTurn m L s v ↔ u = v :=
    fun u v => (vac_turn ((L - 1 : ℕ) : ZMod (m * L)) s).injective.eq_iff
  unfold affGrad
  congr 2
  · rw [← (Equiv.prodCongr (vac_mulEquiv s) (Equiv.refl (Fin 4 × TorusSite (m * L)))).sum_comp fun f =>
      ∑ y : TorusSite (m * L), if fineTurn m L f.1 y = fineTurn m L s x then
        𝒮.kerX m f.2 y * 𝒮.affF m V f a else 0]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun y _ => ?_
    rw [𝒮.vac_affF_turn m s V hS]
    refine if_congr ?_ rfl rfl
    change _ ↔ fineTurn m L (vac_mul s f.1) y = fineTurn m L s x
    rw [← vac_fine_mul, hinj]
  · rw [← (Equiv.prodCongr (vac_mulEquiv s) (Equiv.refl (TorusSite m))).sum_comp fun o =>
      torusQ smoothL5Profile1D L m (coarseTurn m o.1 o.2) (fineTurn m L s x) * 𝒮.affO m V o a]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [𝒮.vac_affO_turn m s V hS]
    change _ = torusQ smoothL5Profile1D L m (coarseTurn m (vac_mul s o.1) o.2) (fineTurn m L s x) * _
    rw [← vac_coarse_mul, vac_torusQ_turn hS.big]
    rfl

lemma vac_predMean_turn (x : TorusSite (m * L)) (a : Fin M.dim) :
    𝒮.predMean m (fun x => V (coarseTurn m s x)) x a = 𝒮.predMean m V (fineTurn m L s x) a := by
  unfold predMean
  rw [← (vac_turn ((L - 1 : ℕ) : ZMod (m * L)) s).sum_comp fun y =>
    𝒮.cov m (fineTurn m L s x) y * 𝒮.affGrad m V y a]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [𝒮.vac_affGrad_turn m s V hS, ← hS.cov s x y]
  rfl

variable (b : ℝ) (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim))

lemma vac_angle_turn :
    𝒮.angle m b (fun x => V (coarseTurn m s x)) (vac_perm (vac_coord m L M.dim s) Z) =
      fun x => 𝒮.angle m b V Z (fineTurn m L s x) := by
  funext x a
  unfold angle
  rw [𝒮.vac_predMean_turn m s V hS, vac_perm_apply]
  rfl

lemma vac_spin_turn :
    𝒮.spin m b (fun x => V (coarseTurn m s x)) (vac_perm (vac_coord m L M.dim s) Z) =
      fun x => 𝒮.spin m b V Z (fineTurn m L s x) := by
  funext x
  unfold spin
  rw [𝒮.vac_angle_turn m s V hS, vac_blockOf_turn]

omit hS in
lemma vac_linF_turn (ξ : TorusSite (m * L) → Fin M.dim → ℝ) (f : FineRow m L) (a : Fin M.dim) :
    𝒮.linF m (fun x => ξ (fineTurn m L s x)) f a = 𝒮.linF m ξ (vac_mul s f.1, f.2) a := by
  unfold linF
  simp only [vac_fine_mul]

omit hS in
lemma vac_linO_turn (hL : 6 ≤ L) (ξ : TorusSite (m * L) → Fin M.dim → ℝ) (o : ObsRow m) (a : Fin M.dim) :
    linO (M := M) (L := L) m (fun x => ξ (fineTurn m L s x)) o a =
      linO (M := M) (L := L) m ξ (vac_mul s o.1, o.2) a := by
  unfold linO
  rw [← (vac_turn ((L - 1 : ℕ) : ZMod (m * L)) s).sum_comp fun x =>
    torusQ smoothL5Profile1D L m (coarseTurn m (vac_mul s o.1) o.2) x * ξ x a]
  congr 2
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← vac_coarse_mul]
  exact congrArg (· * _) (vac_torusQ_turn hL s _ x).symm

/-- **The vertices are permuted by a turn** of the output spins and of the Gaussian field. -/
theorem vac_vertex_turn (i : VacIdx m L) :
    𝒮.vertex m b (fun x => V (coarseTurn m s x)) (vac_perm (vac_coord m L M.dim s) Z) i =
      𝒮.vertex m b V Z (vac_idx m L s i) := by
  have hang := 𝒮.vac_angle_turn m s V hS b Z
  have hspin := 𝒮.vac_spin_turn m s V hS b Z
  have hmean : 𝒮.predMean m (fun x => V (coarseTurn m s x)) =
      fun x => 𝒮.predMean m V (fineTurn m L s x) := by
    funext x a; exact 𝒮.vac_predMean_turn m s V hS x a
  rcases i with ((f | o) | E | (f | o) | x | x)
  · simp only [vertex, hang, hspin, vac_resF_turn, vac_linF_turn, 𝒮.vac_affF_turn m s V hS]
    rfl
  · simp only [vertex, hang, hspin, 𝒮.vac_resO_turn m s V _ hS, vac_linO_turn m s hS.big,
      𝒮.vac_affO_turn m s V hS]
    rfl
  · simp only [vertex, hspin, vac_coarseStack_turn, 𝒮.vac_projError_turn m s _ hS, vac_coarse_mul]
    rfl
  · simp only [vertex, hmean, vac_linF_turn, 𝒮.vac_affF_turn m s V hS]
    rfl
  · simp only [vertex, hmean, vac_linO_turn m s hS.big, 𝒮.vac_affO_turn m s V hS]
    rfl
  · simp only [vertex, hspin]
    have h := vac_anchored_turn ((L - 1 : ℕ) : ZMod (m * L)) (𝒮.spin m b V Z) s x
    exact (congrArg (listsAt 𝒮.T 𝒮.lists b 𝒮.listCut) h).trans
      (vac_listsAt_sym 𝒮.T hS.lists b 𝒮.listCut _ s)
  · simp only [vertex, hang]
    rfl

end Rows

/-! ### 4. Letters with a prescribed cutoff region -/

/-- The letter `exp(-χ v) - 1` of one vertex, with the cutoff `χ` on the angles in `S i`. -/
noncomputable def vac_letterOn (S : VacIdx m L → Finset (TorusSite (m * L))) (R : ℕ) (t b : ℝ)
    (V : TorusConfig M m) (i : VacIdx m L) (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) : ℝ :=
  Real.exp (-((∏ x ∈ S i, angleCut (R * t) (𝒮.angle m b V Z x)) * 𝒮.vertex m b V Z i)) - 1

/-- The activity made from these letters. -/
noncomputable def vac_activityOn (S : VacIdx m L → Finset (TorusSite (m * L))) (R R' : ℕ) (t b : ℝ)
    (V : TorusConfig M m) (X : Finset (TorusSite m)) : ℝ :=
  ∑ A ∈ (Finset.univ : Finset (Finset (VacIdx m L))).filter (fun A : Finset (VacIdx m L) =>
      A.Nonempty ∧ IsSuppConnected (letterSupp (L := L) m R') A ∧
        A.biUnion (letterSupp (L := L) m R') = X),
    ∫ Z, ∏ i ∈ A, 𝒮.vac_letterOn m S R t b V i Z ∂(𝒮.law m)

/-- The sites within distance `2 R` of the block over the anchor of the vertex. -/
def vac_reach (R : ℕ) (i : VacIdx m L) : Finset (TorusSite (m * L)) :=
  Finset.univ.filter fun x => ∃ z, blockOfFine m L z = vacAnchor m i ∧ torusSiteDist (m * L) z x ≤ 2 * R

/-- `vacActivity` is the activity with this region. -/
lemma vac_activity_eq (R R' : ℕ) (t b : ℝ) (V : TorusConfig M m) (X : Finset (TorusSite m)) :
    𝒮.vacActivity m R R' t b V X = 𝒮.vac_activityOn m (vac_reach m R) R R' t b V X := rfl

/-- The region moves with the turns. -/
lemma vac_reach_turn (R : ℕ) (s : Fin 8) (i : VacIdx m L) :
    vac_reach m R (vac_idx m L s i) =
      (vac_reach m R i).image (vac_turn ((L - 1 : ℕ) : ZMod (m * L)) s) := by
  ext x
  obtain ⟨x', rfl⟩ := (vac_turn ((L - 1 : ℕ) : ZMod (m * L)) s).surjective x
  rw [(vac_turn _ s).injective.mem_finset_image]
  simp only [vac_reach, Finset.mem_filter, Finset.mem_univ, true_and, vac_anchor_turn]
  constructor
  · rintro ⟨z, hz, hd⟩
    obtain ⟨z', rfl⟩ := (vac_turn ((L - 1 : ℕ) : ZMod (m * L)) s).surjective z
    refine ⟨z', ?_, ?_⟩
    · have h := vac_blockOf_turn (m := m) (L := L) s z'
      exact (vac_turn (0 : ZMod m) s).injective (h.symm.trans hz)
    · rwa [vac_turn_apply, vac_turn_apply, vac_torusSiteDist_turn] at hd
  · rintro ⟨z, hz, hd⟩
    refine ⟨fineTurn m L s z, by rw [vac_blockOf_turn, hz], ?_⟩
    exact (vac_torusSiteDist_turn _ s z x').le.trans hd

/-- An activity whose cutoff regions move with the turns is invariant under the square group, exactly and at
every period. -/
theorem vac_activityOn_turn (hS : 𝒮.VacSym m) (S : VacIdx m L → Finset (TorusSite (m * L)))
    (hreg : ∀ (s : Fin 8) (i : VacIdx m L),
      S (vac_idx m L s i) = (S i).image (vac_turn ((L - 1 : ℕ) : ZMod (m * L)) s))
    (R R' : ℕ) (t b : ℝ) (s : Fin 8) (V : TorusConfig M m) (X : Finset (TorusSite m)) :
    𝒮.vac_activityOn m S R R' t b (fun x => V (coarseTurn m s x)) X =
      𝒮.vac_activityOn m S R R' t b V (X.image (vac_turn (0 : ZMod m) s)) := by
  have hletter : ∀ i Z, 𝒮.vac_letterOn m S R t b (fun x => V (coarseTurn m s x)) i
      (vac_perm (vac_coord m L M.dim s) Z) = 𝒮.vac_letterOn m S R t b V (vac_idx m L s i) Z := by
    intro i Z
    unfold vac_letterOn
    rw [𝒮.vac_vertex_turn m s V hS, 𝒮.vac_angle_turn m s V hS, hreg,
      Finset.prod_image fun x _ y _ h => (vac_turn _ s).injective h]
    rfl
  unfold vac_activityOn
  refine Finset.sum_equiv (Equiv.finsetCongr (vac_idx m L s)) (fun A => ?_) fun A _ => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.finsetCongr_apply, Finset.map_nonempty]
    rw [vac_connected_map _ _ (vac_turn (0 : ZMod m) s) (vac_supp_turn m L R' s)]
    have h1 : (A.map (vac_idx m L s).toEmbedding).biUnion (letterSupp (L := L) m R') =
        (A.biUnion (letterSupp (L := L) m R')).image (vac_turn (0 : ZMod m) s) := by
      rw [Finset.map_eq_image, Finset.image_biUnion, Finset.biUnion_image]
      exact Finset.biUnion_congr rfl fun i _ => vac_supp_turn m L R' s i
    rw [h1, (Finset.image_injective (vac_turn (0 : ZMod m) s).injective).eq_iff]
  · unfold law
    rw [← vac_integral_perm _ (vac_coord m L M.dim s)]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)
      simp only [Equiv.finsetCongr_apply, Finset.prod_map, hletter]
      rfl
    · intro p p'
      simp only [Matrix.of_apply]
      exact if_congr Iff.rfl (hS.cov s p.1 p'.1) rfl

/-- **The activity of the smooth part is invariant under the square group**, exactly and at every period. -/
theorem vac_activity_turn (hS : 𝒮.VacSym m) (R R' : ℕ) (t b : ℝ) (s : Fin 8)
    (V : TorusConfig M m) (X : Finset (TorusSite m)) :
    𝒮.vacActivity m R R' t b (fun x => V (coarseTurn m s x)) X =
      𝒮.vacActivity m R R' t b V (X.image (vac_turn (0 : ZMod m) s)) := by
  rw [vac_activity_eq, vac_activity_eq]
  exact 𝒮.vac_activityOn_turn m hS _ (vac_reach_turn m R) R R' t b s V X

end StepModel

end PCMMassGap
