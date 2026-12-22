-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitCovModel30B
import Mathlib

/-!
# Section 3, the canonical orbit: the block step on `ℤ²`

The rows, the predicted angles and the vertices of `StepModel`, for the complete kernels and for fields on
`ℤ²`. All objects are functions of one field `ζ` that contains the coarse field `g Y` and the fluctuation
`g Z`. On a torus the model of `SectionThreeStep30B` is the value of these functions at periodic fields.

A shift of the field by a coarse site moves every object by this site.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

/-! ### 1. Turns and shifts -/

/-- Turn of the fine lattice about the center of the block over `0`. -/
def tF (L : ℕ) (g : Fin 8) (x : LatticeSite) : LatticeSite := squareAct ((L - 1 : ℕ) : ℤ) g x

/-- Turn of the coarse lattice about `0`. -/
def tC (g : Fin 8) (Y : LatticeSite) : LatticeSite := squareAct 0 g Y

/-- The inverse turn. -/
def gInv : Fin 8 → Fin 8 := ![0, 3, 2, 1, 4, 5, 6, 7]

lemma squareAct_inv {A : Type*} [AddCommGroup A] (κ : A) (g : Fin 8) (p : A × A) :
    squareAct κ (gInv g) (squareAct κ g p) = p := by
  fin_cases g <;> simp [squareAct, gInv]

lemma squareAct_inv' {A : Type*} [AddCommGroup A] (κ : A) (g : Fin 8) (p : A × A) :
    squareAct κ g (squareAct κ (gInv g) p) = p := by
  fin_cases g <;> simp [squareAct, gInv]

lemma tC_inv (g : Fin 8) (Y : LatticeSite) : tC (gInv g) (tC g Y) = Y := squareAct_inv 0 g Y
lemma tC_inv' (g : Fin 8) (Y : LatticeSite) : tC g (tC (gInv g) Y) = Y := squareAct_inv' 0 g Y
lemma tF_inv (L : ℕ) (g : Fin 8) (x : LatticeSite) : tF L (gInv g) (tF L g x) = x :=
  squareAct_inv _ g x
lemma tF_inv' (L : ℕ) (g : Fin 8) (x : LatticeSite) : tF L g (tF L (gInv g) x) = x :=
  squareAct_inv' _ g x

lemma tC_zero (g : Fin 8) : tC g 0 = 0 := by fin_cases g <;> simp [tC, squareAct] <;> rfl

lemma tC_add (g : Fin 8) (Y a : LatticeSite) : tC g (latAdd Y a) = latAdd (tC g Y) (tC g a) := by
  fin_cases g <;> simp [tC, squareAct, latAdd] <;> ring_nf <;> trivial

lemma tF_add (L : ℕ) (g : Fin 8) (x a : LatticeSite) :
    tF L g (latAdd x (latScale L a)) = latAdd (tF L g x) (latScale L (tC g a)) := by
  fin_cases g <;> simp [tF, tC, squareAct, latAdd, latScale] <;> ring_nf <;> trivial

/-- Block of a fine site. -/
def blk (L : ℕ) (x : LatticeSite) : LatticeSite := coarseOfFine L x

lemma blk_add {L : ℕ} [NeZero L] (x a : LatticeSite) :
    blk L (latAdd x (latScale L a)) = latAdd (blk L x) a := by
  have hL : (L : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne L
  unfold blk coarseOfFine latAdd latScale
  ext
  · simp only; rw [Int.add_mul_ediv_left _ _ hL]
  · simp only; rw [Int.add_mul_ediv_left _ _ hL]

lemma ediv_reflect {L : ℕ} [NeZero L] (x : ℤ) : (((L - 1 : ℕ) : ℤ) - x) / (L : ℤ) = -(x / (L : ℤ)) := by
  have hL : (0 : ℤ) < L := by exact_mod_cast NeZero.pos L
  have h1 : ((L - 1 : ℕ) : ℤ) = L - 1 := by
    have := NeZero.pos L; omega
  have h2 := Int.emod_add_mul_ediv x L
  have h3 := Int.emod_nonneg x hL.ne'
  have h4 := Int.emod_lt_of_pos x hL
  have h5 : ((L - 1 : ℕ) : ℤ) - x = ((L : ℤ) - 1 - x % L) + L * (-(x / L)) := by rw [h1]; linarith
  rw [h5, Int.add_mul_ediv_left _ _ hL.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

/-- The turn of a fine site turns its block. -/
lemma blk_tF {L : ℕ} [NeZero L] (g : Fin 8) (x : LatticeSite) : blk L (tF L g x) = tC g (blk L x) := by
  fin_cases g <;> simp [blk, coarseOfFine, tF, tC, squareAct, ediv_reflect]

/-- Shift of a field by a coarse site. -/
def shFld {d : ℕ} (L : ℕ) (O : LatticeSite) (ζ : Leg d → ℝ) : Leg d → ℝ
  | .inl y => ζ (.inl (shC O y))
  | .inr x => ζ (.inr (shF L O x))

lemma latAdd_assoc_oc (x a b : LatticeSite) : latAdd (latAdd x a) b = latAdd x (latAdd a b) := by
  simp [latAdd, add_assoc]

lemma latAdd_comm_oc (a b : LatticeSite) : latAdd a b = latAdd b a := by simp [latAdd, add_comm]

lemma latScale_add_oc (n : ℤ) (a b : LatticeSite) :
    latScale n (latAdd a b) = latAdd (latScale n a) (latScale n b) := by
  simp [latScale, latAdd, mul_add]

/-- Translation of the lattice. -/
def trE (a : LatticeSite) : LatticeSite ≃ LatticeSite where
  toFun x := latAdd x a
  invFun x := latAdd x (-a.1, -a.2)
  left_inv x := by simp [latAdd]
  right_inv x := by simp [latAdd]

/-! ### 2. Kernel sums of matrices -/

/-- Kernel sum of matrices, entry by entry. -/
noncomputable def ksM {κ : Type} {N : ℕ} (a : κ → ℝ) (W : κ → Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ := matOf fun k => ∑' j, a j * matCoord (W j) k

lemma matCoord_matOf {N : ℕ} (x : MatIdx N → ℝ) (k : MatIdx N) : matCoord (matOf x) k = x k := by
  obtain ⟨i, j, b⟩ := k
  cases b <;> simp [matCoord, matOf]

lemma matCoord_ksM {κ : Type} {N : ℕ} (a : κ → ℝ) (W : κ → Matrix (Fin N) (Fin N) ℂ) (k : MatIdx N) :
    matCoord (ksM a W) k = ∑' j, a j * matCoord (W j) k := matCoord_matOf _ k

lemma ksM_equiv {κ κ' : Type} {N : ℕ} (e : κ' ≃ κ) (a : κ → ℝ) (W : κ → Matrix (Fin N) (Fin N) ℂ) :
    ksM (fun j => a (e j)) (fun j => W (e j)) = ksM a W := by
  unfold ksM
  congr 1
  funext k
  exact e.tsum_eq fun j => a j * matCoord (W j) k

lemma ksM_reindex {κ κ' : Type} {N : ℕ} (e : κ' ≃ κ) {a : κ → ℝ} {a' : κ' → ℝ}
    {W : κ → Matrix (Fin N) (Fin N) ℂ} {W' : κ' → Matrix (Fin N) (Fin N) ℂ}
    (ha : ∀ j, a' j = a (e j)) (hW : ∀ j, W' j = W (e j)) : ksM a' W' = ksM a W := by
  rw [← ksM_equiv e, show a' = fun j => a (e j) from funext ha,
    show W' = fun j => W (e j) from funext hW]

/-- Folding of a kernel sum to a torus. -/
lemma ksM_fold {n N : ℕ} [NeZero n] {K : LatticeSite → ℝ} (hK : Summable fun y => |K y|)
    (W : TorusSite n → Matrix (Fin N) (Fin N) ℂ) :
    ∑ Y : TorusSite n, ((∑' k : LatticeSite, K (latAdd (liftSite Y) (latScale (n : ℤ) k)) : ℝ) : ℂ) •
      W Y = ksM K fun y => W (projTorus n y) := by
  rw [← matOf_matCoord (∑ Y : TorusSite n, _)]
  unfold ksM
  congr 1
  funext k
  have h1 := (hasSum_periodize_sff hK fun Y => matCoord (W Y) k).tsum_eq
  simp only [smul_eq_mul] at h1
  rw [h1]
  have h2 : ∀ S : Finset (TorusSite n), ∀ c : TorusSite n → ℝ,
      matCoord (∑ Y ∈ S, ((c Y : ℝ) : ℂ) • W Y) k = ∑ Y ∈ S, c Y * matCoord (W Y) k := fun S c => by
    classical
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty]; unfold matCoord; split_ifs <;> simp
    | insert Y S hY ih =>
      rw [Finset.sum_insert hY, Finset.sum_insert hY, UM.matCoord_add, UM.matCoord_smul, ih]
  exact h2 _ _

/-! ### 3. The model -/

section Model

variable (M : PCMGroupRep) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {L : ℕ}
  (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (spec : GroupObsSpec M L) (h : ℕ)

/-- Matrices of the representation. -/
abbrev MatM (M : PCMGroupRep) := Matrix (Fin M.repDim) (Fin M.repDim) ℂ

/-- The coarse spin. -/
noncomputable def pV (ζ : Leg M.dim → ℝ) (Y : LatticeSite) : MatM M :=
  expMat T fun a => ζ (.inl (Y, a))

/-- `X' = X_{h+1} V`. -/
noncomputable def pCoarse (ζ : Leg M.dim → ℝ) (g : Fin 8) (e : Fin 4) (Y : LatticeSite) : MatM M :=
  ((StepModel.rowWeight : ℝ) : ℂ) • ksM (fun Z => fam.X_ker (h + 1) (e, Y) Z) fun Z => pV M T ζ (tC g Z)

/-- `X = X_h q`. -/
noncomputable def pFine (q : LatticeSite → MatM M) (g : Fin 8) (e : Fin 4) (x : LatticeSite) : MatM M :=
  ((StepModel.rowWeight : ℝ) : ℂ) • ksM (fun y => fam.X_ker h (e, x) y) fun y => q (tF L g y)

/-- Fine part of `M_h X'`. -/
noncomputable def pNu (ζ : Leg M.dim → ℝ) (g : Fin 8) (e : Fin 4) (x : LatticeSite) : MatM M :=
  ∑ e' : Fin 4, ksM (fun Z => fam.M_fine h (e, x) (e', Z)) fun Z => pCoarse M T fam h ζ g e' Z

/-- Observation part of `M_h X'`. -/
noncomputable def pW (ζ : Leg M.dim → ℝ) (g : Fin 8) (Y : LatticeSite) : MatM M :=
  ∑ e' : Fin 4, ksM (fun Z => fam.X_ker (h + 1) (e', Z) Y) fun Z => pCoarse M T fam h ζ g e' Z

/-- Site of a block. -/
def bSite (L : ℕ) (Y : LatticeSite) (p : Fin L × Fin L) : LatticeSite :=
  latAdd (latScale L Y) ((p.1.val : ℤ), (p.2.val : ℤ))

/-- Block mean. -/
noncomputable def pMean (q : LatticeSite → MatM M) (Y : LatticeSite) : MatM M :=
  ∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) • q (bSite L Y p)

/-- Projected block mean. -/
noncomputable def pProj (q : LatticeSite → MatM M) (Y : LatticeSite) : MatM M :=
  M.ρ (spec.proj (pMean M spec q Y))

/-- The row `X - ν` in the chart of its reference spin. -/
noncomputable def pResF (ζ : Leg M.dim → ℝ) (q : LatticeSite → MatM M) (g : Fin 8) (e : Fin 4)
    (x : LatticeSite) : MatM M :=
  (pFine M fam h q g e x - pNu M T fam h ζ g e x) * (pV M T ζ (blk L (tF L g x)))ᴴ

/-- The row `Y - w` in the chart of its reference spin. -/
noncomputable def pResO (ζ : Leg M.dim → ℝ) (q : LatticeSite → MatM M) (g : Fin 8)
    (Y : LatticeSite) : MatM M :=
  (((StepModel.rowWeight : ℝ) : ℂ) • (pV M T ζ (tC g Y) - pProj M spec q (tC g Y)) -
    pW M T fam h ζ g Y) * (pV M T ζ (tC g Y))ᴴ

/-- Configuration with all angles zero. -/
noncomputable def pBase (L : ℕ) (ζ : Leg M.dim → ℝ) (x : LatticeSite) : MatM M := pV M T ζ (blk L x)

/-- Tangent coordinates of a fine row at angle zero. -/
noncomputable def pAffF (ζ : Leg M.dim → ℝ) (g : Fin 8) (e : Fin 4) (x : LatticeSite)
    (a : Fin M.dim) : ℝ := frobInner (T a) (pResF M T fam h ζ (pBase M T L ζ) g e x)

/-- Tangent coordinates of an observation row at angle zero. -/
noncomputable def pAffO (ζ : Leg M.dim → ℝ) (g : Fin 8) (Y : LatticeSite) (a : Fin M.dim) : ℝ :=
  frobInner (T a) (pResO M T fam spec h ζ (pBase M T L ζ) g Y)

/-- The gradient at a fine site. -/
noncomputable def pGrad (ζ : Leg M.dim → ℝ) (x : LatticeSite) (a : Fin M.dim) : ℝ :=
  StepModel.rowWeight * (∑ g : Fin 8, ∑ e : Fin 4, ∑' y : LatticeSite,
      fam.X_ker h (e, y) (tF L (gInv g) x) * pAffF M T fam h ζ g e y a) -
    StepModel.rowWeight * ∑ g : Fin 8, blockAvgKernel smoothL5Profile1D L (blk L x) x *
      pAffO M T fam spec h ζ g (tC (gInv g) (blk L x)) a

/-- The predicted angles. -/
noncomputable def pMu (ζ : Leg M.dim → ℝ) (x : LatticeSite) (a : Fin M.dim) : ℝ :=
  -∑' y : LatticeSite, fam.C_ker h x y * pGrad M T fam spec h ζ y a

/-- The angles. -/
noncomputable def pAng (ζ : Leg M.dim → ℝ) (x : LatticeSite) (a : Fin M.dim) : ℝ :=
  pMu M T fam spec h ζ x a + ζ (.inr (x, a))

/-- The fine spins as group elements. -/
noncomputable def pG (ζ : Leg M.dim → ℝ) (x : LatticeSite) : M.G :=
  expG M T (pAng M T fam spec h ζ x) * expG M T fun a => ζ (.inl (blk L x, a))

/-- The fine spins. -/
noncomputable def pQ (ζ : Leg M.dim → ℝ) (x : LatticeSite) : MatM M :=
  expMat T (pAng M T fam spec h ζ x) * pV M T ζ (blk L x)

/-- Linear part of a fine row. -/
noncomputable def pLinF (ξ : LatticeSite → Fin M.dim → ℝ) (g : Fin 8) (e : Fin 4) (x : LatticeSite)
    (a : Fin M.dim) : ℝ :=
  StepModel.rowWeight * ∑' y : LatticeSite, fam.X_ker h (e, x) y * ξ (tF L g y) a

/-- Linear part of an observation row. -/
noncomputable def pLinO (L : ℕ) (ξ : LatticeSite → Fin M.dim → ℝ) (g : Fin 8) (Y : LatticeSite)
    (a : Fin M.dim) : ℝ :=
  -(StepModel.rowWeight * ∑ p : Fin L × Fin L, smoothL5BumpWeight L p * ξ (bSite L (tC g Y) p) a)

/-- Energy vertex of a fine row, with the stationary square. -/
noncomputable def pEF (ζ : Leg M.dim → ℝ) (g : Fin 8) (e : Fin 4) (x : LatticeSite) : ℝ :=
  1 / 2 * (frobNormSq (pResF M T fam h ζ (pQ M T fam spec h ζ) g e x) -
      ∑ a, (pLinF M fam h (pAng M T fam spec h ζ) g e x a + pAffF M T fam h ζ g e x a) ^ 2) +
    1 / 2 * ∑ a, (pLinF M fam h (pMu M T fam spec h ζ) g e x a + pAffF M T fam h ζ g e x a) ^ 2

/-- Energy vertex of an observation row, with the stationary square. -/
noncomputable def pEO (ζ : Leg M.dim → ℝ) (g : Fin 8) (Y : LatticeSite) : ℝ :=
  1 / 2 * (frobNormSq (pResO M T fam spec h ζ (pQ M T fam spec h ζ) g Y) -
      ∑ a, (pLinO M L (pAng M T fam spec h ζ) g Y a + pAffO M T fam spec h ζ g Y a) ^ 2) +
    1 / 2 * ∑ a, (pLinO M L (pMu M T fam spec h ζ) g Y a + pAffO M T fam spec h ζ g Y a) ^ 2

/-- Vertex of the projection error at a coarse row. -/
noncomputable def pEC (ζ : Leg M.dim → ℝ) (g : Fin 8) (e : Fin 4) (Y : LatticeSite) : ℝ :=
  frobInner (pCoarse M T fam h ζ g e Y) (ksM (fun Z => fam.X_ker (h + 1) (e, Y) Z) fun Z =>
    ((StepModel.rowWeight : ℝ) : ℂ) • (pMean M spec (pQ M T fam spec h ζ) (tC g Z) -
      pProj M spec (pQ M T fam spec h ζ) (tC g Z)))

/-- The spins seen from a fine site. -/
noncomputable def pCfg (ζ : Leg M.dim → ℝ) (x : LatticeSite) (z : LatticeSite) : M.G :=
  pG M T fam spec h ζ (latAdd x z)

variable {σ : ℝ} (l : CanonLists M σ)

/-- Part of the anchored vertex with the prefactor `b`. -/
noncomputable def pE (ζ : Leg M.dim → ℝ) : ℝ :=
  (∑ g : Fin 8, ∑ e : Fin 4, ∑ p : Fin L × Fin L, pEF M T fam spec h ζ g e (bSite L 0 p)) +
  (∑ g : Fin 8, pEO M T fam spec h ζ g 0) +
  (∑ g : Fin 8, ∑ e : Fin 4, pEC M T fam spec h ζ g e 0) +
  ∑ p : Fin L × Fin L, (evalColor T l.P4 (fun _ => True) (pCfg M T fam spec h ζ (bSite L 0 p)) +
    evalColor T l.P5 (fun _ => True) (pCfg M T fam spec h ζ (bSite L 0 p)) +
    evalColor T l.P6 (fun _ => True) (pCfg M T fam spec h ζ (bSite L 0 p)))

/-- Part of the anchored vertex without prefactor. -/
noncomputable def pI (ζ : Leg M.dim → ℝ) : ℝ :=
  ∑ p : Fin L × Fin L, (evalQuad T l.I2 (fun _ => True) (pCfg M T fam spec h ζ (bSite L 0 p)) +
    evalColor T l.I3 (fun _ => True) (pCfg M T fam spec h ζ (bSite L 0 p)) +
    evalColor T l.I4 (fun _ => True) (pCfg M T fam spec h ζ (bSite L 0 p)) +
    logHaar M T (pAng M T fam spec h ζ (bSite L 0 p)))

/-- Part of the anchored vertex with the prefactor `b⁻¹`. -/
noncomputable def pJ (ζ : Leg M.dim → ℝ) : ℝ :=
  ∑ p : Fin L × Fin L, evalQuad T l.J2 (fun _ => True) (pCfg M T fam spec h ζ (bSite L 0 p))

end Model

/-! ### 4. Shift covariance -/

section Shift

variable {M : PCMGroupRep} (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {L : ℕ} [NeZero L]
  (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (spec : GroupObsSpec M L) (h : ℕ)
  (ζ : Leg M.dim → ℝ)

omit [NeZero L] in
/-- The rows of `X_h` commute with translations. -/
lemma X_shift (h : ℕ) (e : Fin 4) (x y a : LatticeSite) :
    fam.X_ker h (e, latAdd x a) (latAdd y a) = fam.X_ker h (e, x) y := by
  by_cases he : (e : ℕ) < 2
  · have h1 := fun u v => fam.X_direct h ⟨e, he⟩ u v
    have e0 : (⟨((⟨e, he⟩ : Fin 2) : ℕ), Nat.lt_add_right 2 (⟨e, he⟩ : Fin 2).2⟩ : Fin 4) = e := rfl
    simp only [e0] at h1
    rw [h1, h1]
    have c1 : (latAdd y a = ((latAdd x a).1 + (unitAxisStep ⟨e, he⟩).1,
        (latAdd x a).2 + (unitAxisStep ⟨e, he⟩).2)) ↔
        (y = (x.1 + (unitAxisStep ⟨e, he⟩).1, x.2 + (unitAxisStep ⟨e, he⟩).2)) := by
      unfold latAdd
      rw [Prod.ext_iff, Prod.ext_iff]
      constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> simp only at * <;> linarith
    have c2 : (latAdd y a = latAdd x a) ↔ (y = x) := by
      unfold latAdd
      rw [Prod.ext_iff, Prod.ext_iff]
      constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> simp only at * <;> linarith
    simp only [c1, c2]
  · have he2 : (e : ℕ) - 2 < 2 := by omega
    have h1 := fun u v => fam.X_aux h ⟨(e : ℕ) - 2, he2⟩ u v
    have e0 : (⟨((⟨(e : ℕ) - 2, he2⟩ : Fin 2) : ℕ) + 2,
        Nat.add_lt_add_right (⟨(e : ℕ) - 2, he2⟩ : Fin 2).2 2⟩ : Fin 4) = e :=
      Fin.ext (by simp only; omega)
    simp only [e0] at h1
    rw [h1, h1]
    have c1 : (latAdd y a).1 - (latAdd x a).1 = y.1 - x.1 := by simp [latAdd]
    have c2 : (latAdd y a).2 - (latAdd x a).2 = y.2 - x.2 := by simp [latAdd]
    rw [c1, c2]

omit [NeZero L] in
lemma M_fine_shift (h : ℕ) (e e' : Fin 4) (x Y a : LatticeSite) :
    fam.M_fine h (e, latAdd x (latScale L a)) (e', latAdd Y a) = fam.M_fine h (e, x) (e', Y) :=
  fam.M_translation h e e' x Y a

lemma C_shift (hL : 6 ≤ L) (h : ℕ) (x y a : LatticeSite) :
    fam.C_ker h (latAdd x (latScale L a)) (latAdd y (latScale L a)) = fam.C_ker h x y :=
  (fam_trans_inv hL fam h).2.1 a x y

omit [NeZero L] in
lemma pV_shift (O Y : LatticeSite) : pV M T (shFld L O ζ) Y = pV M T ζ (latAdd Y O) := rfl

omit [NeZero L] in
lemma pCoarse_shift (g : Fin 8) (e : Fin 4) (Y a : LatticeSite) :
    pCoarse M T fam h (shFld L (tC g a) ζ) g e Y = pCoarse M T fam h ζ g e (latAdd Y a) := by
  unfold pCoarse
  congr 1
  refine ksM_reindex (trE a) (fun Z => (X_shift fam (h + 1) e Y Z a).symm) fun Z => ?_
  change _ = pV M T ζ (tC g (latAdd Z a))
  rw [tC_add, pV_shift]

omit [NeZero L] in
/-- A fine row of a shifted configuration. -/
lemma pFine_shift {q q' : LatticeSite → MatM M} {a : LatticeSite} (g : Fin 8)
    (hq : ∀ y, q' y = q (latAdd y (latScale L (tC g a)))) (e : Fin 4) (x : LatticeSite) :
    pFine M fam h q' g e x = pFine M fam h q g e (latAdd x (latScale L a)) := by
  unfold pFine
  congr 1
  refine ksM_reindex (trE (latScale L a)) (fun y => (X_shift fam h e x y (latScale L a)).symm)
    fun y => ?_
  change _ = q (tF L g (latAdd y (latScale L a)))
  rw [tF_add, hq]

omit [NeZero L] in
lemma pNu_shift (g : Fin 8) (e : Fin 4) (x a : LatticeSite) :
    pNu M T fam h (shFld L (tC g a) ζ) g e x = pNu M T fam h ζ g e (latAdd x (latScale L a)) := by
  unfold pNu
  refine Finset.sum_congr rfl fun e' _ => ?_
  exact ksM_reindex (trE a) (fun Z => (M_fine_shift fam h e e' x Z a).symm)
    fun Z => pCoarse_shift T fam h ζ g e' Z a

omit [NeZero L] in
lemma pW_shift (g : Fin 8) (Y a : LatticeSite) :
    pW M T fam h (shFld L (tC g a) ζ) g Y = pW M T fam h ζ g (latAdd Y a) := by
  unfold pW
  refine Finset.sum_congr rfl fun e' _ => ?_
  exact ksM_reindex (trE a) (fun Z => (X_shift fam (h + 1) e' Z Y a).symm)
    fun Z => pCoarse_shift T fam h ζ g e' Z a

lemma pResF_shift {q q' : LatticeSite → MatM M} {a : LatticeSite} (g : Fin 8)
    (hq : ∀ y, q' y = q (latAdd y (latScale L (tC g a)))) (e : Fin 4) (x : LatticeSite) :
    pResF M T fam h (shFld L (tC g a) ζ) q' g e x = pResF M T fam h ζ q g e (latAdd x (latScale L a)) := by
  unfold pResF
  rw [pFine_shift fam h g hq, pNu_shift, pV_shift, tF_add, blk_add]

omit [NeZero L] in
lemma bSite_add (Y a : LatticeSite) (p : Fin L × Fin L) :
    bSite L (latAdd Y a) p = latAdd (bSite L Y p) (latScale L a) := by
  unfold bSite latAdd latScale
  ext <;> simp only <;> ring

omit [NeZero L] in
lemma pMean_shift {q q' : LatticeSite → MatM M} {O : LatticeSite}
    (hq : ∀ y, q' y = q (latAdd y (latScale L O))) (Y : LatticeSite) :
    pMean M spec q' Y = pMean M spec q (latAdd Y O) := by
  unfold pMean
  exact Finset.sum_congr rfl fun p _ => by rw [hq, bSite_add]

omit [NeZero L] in
lemma pProj_shift {q q' : LatticeSite → MatM M} {O : LatticeSite}
    (hq : ∀ y, q' y = q (latAdd y (latScale L O))) (Y : LatticeSite) :
    pProj M spec q' Y = pProj M spec q (latAdd Y O) := by
  unfold pProj; rw [pMean_shift spec hq]

omit [NeZero L] in
lemma pResO_shift {q q' : LatticeSite → MatM M} {a : LatticeSite} (g : Fin 8)
    (hq : ∀ y, q' y = q (latAdd y (latScale L (tC g a)))) (Y : LatticeSite) :
    pResO M T fam spec h (shFld L (tC g a) ζ) q' g Y = pResO M T fam spec h ζ q g (latAdd Y a) := by
  unfold pResO
  rw [pProj_shift spec hq, pW_shift, pV_shift, tC_add]

lemma pBase_shift (O x : LatticeSite) :
    pBase M T L (shFld L O ζ) x = pBase M T L ζ (latAdd x (latScale L O)) := by
  unfold pBase; rw [pV_shift, blk_add]

lemma pAffF_shift (g : Fin 8) (e : Fin 4) (x a : LatticeSite) (c : Fin M.dim) :
    pAffF M T fam h (shFld L (tC g a) ζ) g e x c = pAffF M T fam h ζ g e (latAdd x (latScale L a)) c := by
  unfold pAffF; rw [pResF_shift T fam h ζ g fun y => pBase_shift T ζ (tC g a) y]

lemma pAffO_shift (g : Fin 8) (Y a : LatticeSite) (c : Fin M.dim) :
    pAffO M T fam spec h (shFld L (tC g a) ζ) g Y c = pAffO M T fam spec h ζ g (latAdd Y a) c := by
  unfold pAffO; rw [pResO_shift T fam spec h ζ g fun y => pBase_shift T ζ (tC g a) y]

omit [NeZero L] in
lemma blockAvgKernel_shift_oc (w x a : LatticeSite) :
    blockAvgKernel smoothL5Profile1D L (latAdd w a) (latAdd x (latScale L a)) =
      blockAvgKernel smoothL5Profile1D L w x := by
  unfold blockAvgKernel latAdd latScale
  simp only
  have c1 : (L : ℤ) * (w.1 + a.1) = L * w.1 + L * a.1 := by ring
  have c2 : (L : ℤ) * (w.2 + a.2) = L * w.2 + L * a.2 := by ring
  rw [c1, c2]
  have d1 : x.1 + L * a.1 - (L * w.1 + L * a.1) = x.1 - L * w.1 := by ring
  have d2 : x.2 + L * a.2 - (L * w.2 + L * a.2) = x.2 - L * w.2 := by ring
  rw [d1, d2]
  have e : ((L : ℤ) * w.1 + L * a.1 ≤ x.1 + L * a.1 ∧ x.1 + L * a.1 < L * w.1 + L * a.1 + L ∧
      (L : ℤ) * w.2 + L * a.2 ≤ x.2 + L * a.2 ∧ x.2 + L * a.2 < L * w.2 + L * a.2 + L) ↔
      ((L : ℤ) * w.1 ≤ x.1 ∧ x.1 < L * w.1 + L ∧ (L : ℤ) * w.2 ≤ x.2 ∧ x.2 < L * w.2 + L) := by
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  simp only [e]

lemma pGrad_shift (O x : LatticeSite) (c : Fin M.dim) :
    pGrad M T fam spec h (shFld L O ζ) x c = pGrad M T fam spec h ζ (latAdd x (latScale L O)) c := by
  unfold pGrad
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun e _ => ?_
    have hO : O = tC g (tC (gInv g) O) := (tC_inv' g O).symm
    rw [← (trE (latScale L (tC (gInv g) O))).tsum_eq fun y =>
      fam.X_ker h (e, y) (tF L (gInv g) (latAdd x (latScale L O))) * pAffF M T fam h ζ g e y c]
    refine tsum_congr fun y => ?_
    change _ = fam.X_ker h (e, latAdd y (latScale L (tC (gInv g) O)))
      (tF L (gInv g) (latAdd x (latScale L O))) *
        pAffF M T fam h ζ g e (latAdd y (latScale L (tC (gInv g) O))) c
    rw [tF_add, X_shift, ← pAffF_shift, ← hO]
  · congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    have hO : O = tC g (tC (gInv g) O) := (tC_inv' g O).symm
    rw [blk_add, blockAvgKernel_shift_oc, tC_add, ← pAffO_shift, ← hO]

lemma pMu_shift (hL : 6 ≤ L) (O x : LatticeSite) (c : Fin M.dim) :
    pMu M T fam spec h (shFld L O ζ) x c = pMu M T fam spec h ζ (latAdd x (latScale L O)) c := by
  unfold pMu
  congr 1
  rw [← (trE (latScale L O)).tsum_eq fun y =>
    fam.C_ker h (latAdd x (latScale L O)) y * pGrad M T fam spec h ζ y c]
  refine tsum_congr fun y => ?_
  change _ = fam.C_ker h (latAdd x (latScale L O)) (latAdd y (latScale L O)) *
    pGrad M T fam spec h ζ (latAdd y (latScale L O)) c
  rw [C_shift fam hL, pGrad_shift]

lemma pAng_shift (hL : 6 ≤ L) (O x : LatticeSite) (c : Fin M.dim) :
    pAng M T fam spec h (shFld L O ζ) x c = pAng M T fam spec h ζ (latAdd x (latScale L O)) c := by
  unfold pAng; rw [pMu_shift T fam spec h ζ hL]; rfl

lemma pG_shift (hL : 6 ≤ L) (O x : LatticeSite) :
    pG M T fam spec h (shFld L O ζ) x = pG M T fam spec h ζ (latAdd x (latScale L O)) := by
  unfold pG
  rw [blk_add, show pAng M T fam spec h (shFld L O ζ) x =
    pAng M T fam spec h ζ (latAdd x (latScale L O)) from funext (pAng_shift T fam spec h ζ hL O x)]
  rfl

lemma pQ_shift (hL : 6 ≤ L) (O x : LatticeSite) :
    pQ M T fam spec h (shFld L O ζ) x = pQ M T fam spec h ζ (latAdd x (latScale L O)) := by
  unfold pQ
  rw [blk_add, show pAng M T fam spec h (shFld L O ζ) x =
    pAng M T fam spec h ζ (latAdd x (latScale L O)) from funext (pAng_shift T fam spec h ζ hL O x)]
  rfl

end Shift

end PCMMassGap
