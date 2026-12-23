-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitSymList30B
import Mathlib

/-!
# Section 3, the canonical orbit: square symmetry of the anchored vertex

A symmetry of the square acts on the coarse field about the anchor and on the fluctuation about the center of the block. The rows
are averaged over the eight symmetries, so that the anchored vertex does not change (`parts_turn`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

/-! ### 1. Composition of the symmetries -/

/-- Composition table: `sqMul g₀ g` is `g` followed by `g₀`. -/
def sqMul : Fin 8 → Fin 8 → Fin 8 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7], ![1, 2, 3, 0, 5, 6, 7, 4], ![2, 3, 0, 1, 6, 7, 4, 5], ![3, 0, 1, 2, 7, 4, 5, 6],
    ![4, 7, 6, 5, 0, 3, 2, 1], ![5, 4, 7, 6, 1, 0, 3, 2], ![6, 5, 4, 7, 2, 1, 0, 3], ![7, 6, 5, 4, 3, 2, 1, 0]]

lemma squareAct_mul {A : Type*} [AddCommGroup A] (κ : A) (g₀ g : Fin 8) (p : A × A) :
    squareAct κ g₀ (squareAct κ g p) = squareAct κ (sqMul g₀ g) p := by
  fin_cases g₀ <;> fin_cases g <;> simp [squareAct, sqMul]

lemma tC_mul (g₀ g : Fin 8) (Y : LatticeSite) : tC g₀ (tC g Y) = tC (sqMul g₀ g) Y := squareAct_mul 0 g₀ g Y
lemma tF_mul (L : ℕ) (g₀ g : Fin 8) (x : LatticeSite) : tF L g₀ (tF L g x) = tF L (sqMul g₀ g) x :=
  squareAct_mul _ g₀ g x

/-- Composition with a fixed symmetry permutes the symmetries. -/
def sqPerm (g₀ : Fin 8) : Fin 8 ≃ Fin 8 where
  toFun := sqMul g₀
  invFun := sqMul (gInv g₀)
  left_inv := by revert g₀; decide
  right_inv := by revert g₀; decide

lemma gInv_mul (g₀ g : Fin 8) : sqMul (gInv (sqMul g₀ g)) g₀ = gInv g := by revert g₀ g; decide

lemma squareSym_eq_tC (g : Fin 8) (r : LatticeSite) : squareSym g r = tC g r := by
  fin_cases g <;> simp [squareSym, tC, squareAct]

lemma tF_latAdd (L : ℕ) (g : Fin 8) (x z : LatticeSite) : tF L g (latAdd x z) = latAdd (tF L g x) (tC g z) := by
  rw [tF_eq_tC g (latAdd x z), tF_eq_tC g x, tC_add, latAdd_assoc_oc, latAdd_assoc_oc, latAdd_comm_oc (tC g z)]

section Turn

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ : ℝ} (h : ℕ)
  (g₀ : Fin 8) (ζ : Leg M.dim → ℝ)

/-- The turned field. -/
def sqFld (L : ℕ) (g₀ : Fin 8) {d : ℕ} (ζ : Leg d → ℝ) : Leg d → ℝ
  | .inl p => ζ (.inl (tC g₀ p.1, p.2))
  | .inr p => ζ (.inr (tF L g₀ p.1, p.2))

omit [NeZero L] in
lemma tuCoarse (g : Fin 8) (e : Fin 4) (Y : LatticeSite) :
    pCoarse M T fam h (sqFld L g₀ ζ) g e Y = pCoarse M T fam h ζ (sqMul g₀ g) e Y := by
  unfold pCoarse
  have h1 : ∀ Z, pV M T (sqFld L g₀ ζ) (tC g Z) = pV M T ζ (tC (sqMul g₀ g) Z) := fun Z => by
    rw [← tC_mul]; rfl
  simp only [h1]

omit [NeZero L] in
lemma tuNu (g : Fin 8) (e : Fin 4) (x : LatticeSite) :
    pNu M T fam h (sqFld L g₀ ζ) g e x = pNu M T fam h ζ (sqMul g₀ g) e x := by
  unfold pNu; simp only [tuCoarse]

omit [NeZero L] in
lemma tuW (g : Fin 8) (Y : LatticeSite) :
    pW M T fam h (sqFld L g₀ ζ) g Y = pW M T fam h ζ (sqMul g₀ g) Y := by
  unfold pW; simp only [tuCoarse]

variable (q : LatticeSite → MatM M)

lemma tuResF (g : Fin 8) (e : Fin 4) (x : LatticeSite) :
    pResF M T fam h (sqFld L g₀ ζ) (fun y => q (tF L g₀ y)) g e x = pResF M T fam h ζ q (sqMul g₀ g) e x := by
  have h1 : pFine M fam h (fun y => q (tF L g₀ y)) g e x = pFine M fam h q (sqMul g₀ g) e x := by
    unfold pFine; simp only [tF_mul]
  have h2 : pV M T (sqFld L g₀ ζ) (blk L (tF L g x)) = pV M T ζ (blk L (tF L (sqMul g₀ g) x)) := by
    rw [← tF_mul, blk_tF g₀]; rfl
  unfold pResF
  rw [h1, h2, tuNu]

/-- Block means of a turned real field. -/
lemma mean_turn (hL : 6 ≤ L) (f : LatticeSite → ℝ) (Y : LatticeSite) :
    ∑ p : Fin L × Fin L, smoothL5BumpWeight L p * f (tF L g₀ (bSite L Y p)) =
      ∑ p : Fin L × Fin L, smoothL5BumpWeight L p * f (bSite L (tC g₀ Y) p) := by
  rw [← Q_sum_eq hL Y fun x => f (tF L g₀ x), ← Q_sum_eq hL (tC g₀ Y) f,
    ← (tFE L g₀).tsum_eq fun x => blockAvgKernel smoothL5Profile1D L (tC g₀ Y) x * f x]
  refine tsum_congr fun x => ?_
  change _ = blockAvgKernel smoothL5Profile1D L (tC g₀ Y) (tF L g₀ x) * f (tF L g₀ x)
  rw [blockAvgKernel_turn]

lemma tuMean (H₀ : StepCtx M T L fam spec τ) (Y : LatticeSite) :
    pMean M spec (fun y => q (tF L g₀ y)) Y = pMean M spec q (tC g₀ Y) := by
  rw [← matOf_matCoord (pMean M spec q (tC g₀ Y)), ← matOf_matCoord (pMean M spec _ Y)]
  congr 1
  funext k
  have h1 : ∀ (q : LatticeSite → MatM M) (Y : LatticeSite), matCoord (pMean M spec q Y) k =
      ∑ p : Fin L × Fin L, smoothL5BumpWeight L p * matCoord (q (bSite L Y p)) k := fun q Y => by
    have h2 : ∀ S : Finset (Fin L × Fin L), matCoord (∑ p ∈ S, (spec.b_wt p : ℂ) • q (bSite L Y p)) k =
        ∑ p ∈ S, smoothL5BumpWeight L p * matCoord (q (bSite L Y p)) k := by
      classical
      intro S
      induction S using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.sum_empty]; unfold matCoord; split_ifs <;> simp
      | insert p S hp ih =>
        rw [Finset.sum_insert hp, Finset.sum_insert hp, UM.matCoord_add, UM.matCoord_smul, ih, H₀.wt]
    exact h2 Finset.univ
  rw [h1, h1]
  exact mean_turn g₀ H₀.six (fun x => matCoord (q x) k) Y

lemma tuProj (H₀ : StepCtx M T L fam spec τ) (Y : LatticeSite) :
    pProj M spec (fun y => q (tF L g₀ y)) Y = pProj M spec q (tC g₀ Y) := by
  unfold pProj; rw [tuMean g₀ q H₀]

lemma tuResO (H₀ : StepCtx M T L fam spec τ) (g : Fin 8) (Y : LatticeSite) :
    pResO M T fam spec h (sqFld L g₀ ζ) (fun y => q (tF L g₀ y)) g Y =
      pResO M T fam spec h ζ q (sqMul g₀ g) Y := by
  have h2 : pV M T (sqFld L g₀ ζ) (tC g Y) = pV M T ζ (tC (sqMul g₀ g) Y) := by rw [← tC_mul]; rfl
  unfold pResO
  rw [h2, tuProj g₀ q H₀, tC_mul, tuW]

lemma tuBase : pBase M T L (sqFld L g₀ ζ) = fun y => pBase M T L ζ (tF L g₀ y) := by
  funext y; unfold pBase; rw [blk_tF]; rfl

lemma tuAffF (g : Fin 8) (e : Fin 4) (x : LatticeSite) (a : Fin M.dim) :
    pAffF M T fam h (sqFld L g₀ ζ) g e x a = pAffF M T fam h ζ (sqMul g₀ g) e x a := by
  unfold pAffF; rw [tuBase, tuResF]

lemma tuAffO (H₀ : StepCtx M T L fam spec τ) (g : Fin 8) (Y : LatticeSite) (a : Fin M.dim) :
    pAffO M T fam spec h (sqFld L g₀ ζ) g Y a = pAffO M T fam spec h ζ (sqMul g₀ g) Y a := by
  unfold pAffO; rw [tuBase, tuResO h g₀ ζ _ H₀]

lemma tuGrad (H₀ : StepCtx M T L fam spec τ) (x : LatticeSite) (a : Fin M.dim) :
    pGrad M T fam spec h (sqFld L g₀ ζ) x a = pGrad M T fam spec h ζ (tF L g₀ x) a := by
  have h1 : ∀ g, tF L (gInv g) x = tF L (gInv (sqMul g₀ g)) (tF L g₀ x) := fun g => by
    rw [tF_mul, gInv_mul]
  have h2 : ∀ g, tC (gInv g) (blk L x) = tC (gInv (sqMul g₀ g)) (blk L (tF L g₀ x)) := fun g => by
    rw [blk_tF, tC_mul, gInv_mul]
  have h3 : blockAvgKernel smoothL5Profile1D L (blk L (tF L g₀ x)) (tF L g₀ x) =
      blockAvgKernel smoothL5Profile1D L (blk L x) x := by rw [blk_tF, blockAvgKernel_turn]
  unfold pGrad
  simp only [tuAffF, tuAffO h g₀ ζ H₀, h3]
  congr 2
  · rw [← (sqPerm g₀).sum_comp fun g => ∑ e : Fin 4, ∑' y : LatticeSite,
      fam.X_ker h (e, y) (tF L (gInv g) (tF L g₀ x)) * pAffF M T fam h ζ g e y a]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun e _ => tsum_congr fun y => ?_
    rw [h1 g]; rfl
  · rw [← (sqPerm g₀).sum_comp fun g => blockAvgKernel smoothL5Profile1D L (blk L x) x *
      pAffO M T fam spec h ζ g (tC (gInv g) (blk L (tF L g₀ x))) a]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [h2 g]; rfl

lemma tuMu (H₀ : StepCtx M T L fam spec τ) (x : LatticeSite) (a : Fin M.dim) :
    pMu M T fam spec h (sqFld L g₀ ζ) x a = pMu M T fam spec h ζ (tF L g₀ x) a := by
  unfold pMu
  rw [← (tFE L g₀).tsum_eq fun y => fam.C_ker h (tF L g₀ x) y * pGrad M T fam spec h ζ y a]
  congr 1
  refine tsum_congr fun y => ?_
  change _ = fam.C_ker h (tF L g₀ x) (tF L g₀ y) * pGrad M T fam spec h ζ (tF L g₀ y) a
  rw [(fam_square_inv fam H₀.six g₀ h).2.1, tuGrad h g₀ ζ H₀]

lemma tuAng (H₀ : StepCtx M T L fam spec τ) :
    pAng M T fam spec h (sqFld L g₀ ζ) = fun x => pAng M T fam spec h ζ (tF L g₀ x) := by
  funext x a; unfold pAng; rw [tuMu h g₀ ζ H₀]; rfl

lemma tuQ (H₀ : StepCtx M T L fam spec τ) :
    pQ M T fam spec h (sqFld L g₀ ζ) = fun x => pQ M T fam spec h ζ (tF L g₀ x) := by
  funext x; unfold pQ; rw [tuAng h g₀ ζ H₀, blk_tF]; rfl

lemma tuG (H₀ : StepCtx M T L fam spec τ) (x : LatticeSite) :
    pG M T fam spec h (sqFld L g₀ ζ) x = pG M T fam spec h ζ (tF L g₀ x) := by
  unfold pG; rw [tuAng h g₀ ζ H₀, blk_tF]; rfl

/-! ### 2. Rows of the vertex -/

omit [NeZero L] in
lemma tuLinF (ξ : LatticeSite → Fin M.dim → ℝ) (g : Fin 8) (e : Fin 4) (x : LatticeSite) (a : Fin M.dim) :
    pLinF M fam h (fun y => ξ (tF L g₀ y)) g e x a = pLinF M fam h ξ (sqMul g₀ g) e x a := by
  unfold pLinF; simp only [tF_mul]

lemma tuLinO (hL : 6 ≤ L) (ξ : LatticeSite → Fin M.dim → ℝ) (g : Fin 8) (Y : LatticeSite) (a : Fin M.dim) :
    pLinO M L (fun y => ξ (tF L g₀ y)) g Y a = pLinO M L ξ (sqMul g₀ g) Y a := by
  unfold pLinO; rw [mean_turn g₀ hL (fun x => ξ x a), tC_mul]

lemma tuMu' (H₀ : StepCtx M T L fam spec τ) :
    pMu M T fam spec h (sqFld L g₀ ζ) = fun x => pMu M T fam spec h ζ (tF L g₀ x) := by
  funext x a; exact tuMu h g₀ ζ H₀ x a

lemma tuEF (H₀ : StepCtx M T L fam spec τ) (g : Fin 8) (e : Fin 4) (x : LatticeSite) :
    pEF M T fam spec h (sqFld L g₀ ζ) g e x = pEF M T fam spec h ζ (sqMul g₀ g) e x := by
  unfold pEF
  rw [tuQ h g₀ ζ H₀, tuAng h g₀ ζ H₀, tuMu' h g₀ ζ H₀, tuResF]
  simp only [tuLinF, tuAffF]

lemma tuEO (H₀ : StepCtx M T L fam spec τ) (g : Fin 8) (Y : LatticeSite) :
    pEO M T fam spec h (sqFld L g₀ ζ) g Y = pEO M T fam spec h ζ (sqMul g₀ g) Y := by
  unfold pEO
  rw [tuQ h g₀ ζ H₀, tuAng h g₀ ζ H₀, tuMu' h g₀ ζ H₀, tuResO h g₀ ζ _ H₀]
  simp only [tuLinO g₀ H₀.six, tuAffO h g₀ ζ H₀]

lemma tuEC (H₀ : StepCtx M T L fam spec τ) (g : Fin 8) (e : Fin 4) (Y : LatticeSite) :
    pEC M T fam spec h (sqFld L g₀ ζ) g e Y = pEC M T fam spec h ζ (sqMul g₀ g) e Y := by
  unfold pEC
  rw [tuQ h g₀ ζ H₀, tuCoarse]
  simp only [tuMean g₀ _ H₀, tuProj g₀ _ H₀, tC_mul]

/-! ### 3. Lists -/

omit [NeZero L] in
lemma relCoord_turn (q : LatticeSite → M.G) (z : LatticeSite) (a : Fin M.dim) :
    relCoord M T (fun x => q (tC g₀ x)) z a = relCoord M T q (tC g₀ z) a := by
  unfold relCoord
  have : tC g₀ (0, 0) = (0, 0) := tC_zero g₀
  change frobInner (T a) (M.ρ (q (tC g₀ z)) * (M.ρ (q (tC g₀ (0, 0))))ᴴ - 1) = _
  rw [this]

omit [NeZero L] in
lemma evalColor_turn {σ : ℝ} {n : ℕ} {c : ColorList M n σ} (hc : c.IsInvariant T) (q : LatticeSite → M.G) :
    evalColor T c (fun _ => True) (fun x => q (tC g₀ x)) = evalColor T c (fun _ => True) q := by
  let e : (Fin n → Fin M.dim) × (Fin n → LatticeSite) ≃ (Fin n → Fin M.dim) × (Fin n → LatticeSite) :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr (Equiv.refl _) (tCE g₀))
  unfold evalColor
  simp only [ite_true]
  rw [← e.tsum_eq fun p => c.coeff p * ∏ i, relCoord M T q (p.2 i) (p.1 i)]
  refine tsum_congr fun p => ?_
  have h1 : c.coeff (e p) = c.coeff p := by
    have := hc.2 g₀ p.2 p.1
    simp only [squareSym_eq_tC] at this
    exact this
  rw [h1]
  simp only [relCoord_turn]
  rfl

omit [NeZero L] in
lemma unitSteps_turn (f : LatticeSite → ℝ) : ∑ e ∈ unitSteps2D, f (tC g₀ e) = ∑ e ∈ unitSteps2D, f e := by
  have h1 : unitSteps2D.image (tC g₀) = unitSteps2D := by revert g₀; decide
  conv_rhs => rw [← h1]
  exact (Finset.sum_image fun a _ b _ hab => (tCE g₀).injective hab).symm

omit [NeZero L] in
lemma quadPacket_turn (q : LatticeSite → M.G) (p : LatticeSite × LatticeSite) :
    quadPacket M T (fun x => q (tC g₀ x)) p = quadPacket M T q p := by
  unfold quadPacket compS
  simp only [relCoord_turn, squareSym_eq_tC, tC_mul]
  rw [unitSteps_turn g₀ fun e => ∑ a, relCoord M T q e a ^ 2]
  congr 2
  exact (sqPerm g₀).sum_comp fun g => ∑ a, relCoord M T q (tC g p.1) a * relCoord M T q (tC g p.2) a

omit [NeZero L] in
lemma evalQuad_turn {σ : ℝ} (c : FullQuadCoeffSpace σ) (q : LatticeSite → M.G) :
    evalQuad T c (fun _ => True) (fun x => q (tC g₀ x)) = evalQuad T c (fun _ => True) q := by
  unfold evalQuad
  exact tsum_congr fun p => by rw [quadPacket_turn]

/-- A symmetry permutes the sites of the block. -/
lemma block_turn (f : LatticeSite → ℝ) :
    ∑ p : Fin L × Fin L, f (tF L g₀ (bSite L 0 p)) = ∑ p : Fin L × Fin L, f (bSite L 0 p) := by
  classical
  let θ : Fin L × Fin L → Fin L × Fin L := match g₀ with
    | ⟨0, _⟩ => fun p => (p.1, p.2)
    | ⟨1, _⟩ => fun p => (Fin.rev p.2, p.1)
    | ⟨2, _⟩ => fun p => (Fin.rev p.1, Fin.rev p.2)
    | ⟨3, _⟩ => fun p => (p.2, Fin.rev p.1)
    | ⟨4, _⟩ => fun p => (p.1, Fin.rev p.2)
    | ⟨5, _⟩ => fun p => (p.2, p.1)
    | ⟨6, _⟩ => fun p => (Fin.rev p.1, p.2)
    | ⟨7, _⟩ => fun p => (Fin.rev p.2, Fin.rev p.1)
  have hθ : ∀ p, bSite L 0 (θ p) = tF L g₀ (bSite L 0 p) := fun p => by
    have hb : ∀ p : Fin L × Fin L, bSite L 0 p = (((p.1 : ℕ) : ℤ), ((p.2 : ℕ) : ℤ)) := fun p => by
      unfold bSite latAdd latScale; simp
    rw [hb, hb]
    have hLpos := NeZero.pos L
    have hL1 : ((L - 1 : ℕ) : ℤ) = (L : ℤ) - 1 := by omega
    fin_cases g₀ <;> simp [θ, tF, squareAct, hL1] <;> (try constructor) <;> omega
  have hinjb : Function.Injective (bSite L 0) := fun p p' hp => by
    have hb : ∀ p : Fin L × Fin L, bSite L 0 p = (((p.1 : ℕ) : ℤ), ((p.2 : ℕ) : ℤ)) := fun p => by
      unfold bSite latAdd latScale; simp
    rw [hb, hb] at hp
    have h1 := congrArg Prod.fst hp
    have h2 := congrArg Prod.snd hp
    simp only [Nat.cast_inj] at h1 h2
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hinj : Function.Injective θ := fun p p' hp => by
    have h1 := congrArg (bSite L 0) hp
    rw [hθ, hθ] at h1
    exact hinjb ((tFE L g₀).injective h1)
  have hbij : Function.Bijective θ := Finite.injective_iff_bijective.mp hinj
  rw [← hbij.sum_comp fun p => f (bSite L 0 p)]
  exact Finset.sum_congr rfl fun p _ => by rw [hθ]

/-- **Square symmetry of the three parts of the anchored vertex.** -/
theorem parts_turn (H₀ : StepCtx M T L fam spec τ) {σ : ℝ} {l : CanonLists M σ} (hl : l.IsInvariant T) :
    pE M T fam spec h l (sqFld L g₀ ζ) = pE M T fam spec h l ζ ∧
      pI M T fam spec h l (sqFld L g₀ ζ) = pI M T fam spec h l ζ ∧
      pJ M T fam spec h l (sqFld L g₀ ζ) = pJ M T fam spec h l ζ := by
  have hcfg : ∀ x, pCfg M T fam spec h (sqFld L g₀ ζ) x =
      fun z => pCfg M T fam spec h ζ (tF L g₀ x) (tC g₀ z) := fun x => by
    funext z; unfold pCfg; rw [tuG h g₀ ζ H₀, tF_latAdd]
  obtain ⟨h4, h5, h3, h6, h4'⟩ := hl
  refine ⟨?_, ?_, ?_⟩
  · unfold pE
    simp only [tuEF h g₀ ζ H₀, tuEO h g₀ ζ H₀, tuEC h g₀ ζ H₀, hcfg, evalColor_turn g₀ h4, evalColor_turn g₀ h5,
      evalColor_turn g₀ h6]
    have e1 := (sqPerm g₀).sum_comp fun g => ∑ e : Fin 4, ∑ p : Fin L × Fin L,
      pEF M T fam spec h ζ g e (bSite L 0 p)
    have e2 := (sqPerm g₀).sum_comp fun g => pEO M T fam spec h ζ g 0
    have e3 := (sqPerm g₀).sum_comp fun g => ∑ e : Fin 4, pEC M T fam spec h ζ g e 0
    change (∑ g, ∑ e : Fin 4, ∑ p : Fin L × Fin L, pEF M T fam spec h ζ (sqMul g₀ g) e (bSite L 0 p)) = _ at e1
    change (∑ g, pEO M T fam spec h ζ (sqMul g₀ g) 0) = _ at e2
    change (∑ g, ∑ e : Fin 4, pEC M T fam spec h ζ (sqMul g₀ g) e 0) = _ at e3
    rw [e1, e2, e3, block_turn g₀ fun x => evalColor T l.P4 (fun _ => True) (pCfg M T fam spec h ζ x) +
        evalColor T l.P5 (fun _ => True) (pCfg M T fam spec h ζ x) +
        evalColor T l.P6 (fun _ => True) (pCfg M T fam spec h ζ x)]
  · unfold pI
    simp only [hcfg, evalQuad_turn, evalColor_turn g₀ h3, evalColor_turn g₀ h4', tuAng h g₀ ζ H₀]
    exact block_turn g₀ fun x => evalQuad T l.I2 (fun _ => True) (pCfg M T fam spec h ζ x) +
      evalColor T l.I3 (fun _ => True) (pCfg M T fam spec h ζ x) +
      evalColor T l.I4 (fun _ => True) (pCfg M T fam spec h ζ x) + logHaar M T (pAng M T fam spec h ζ x)
  · unfold pJ
    simp only [hcfg, evalQuad_turn]
    exact block_turn g₀ fun x => evalQuad T l.J2 (fun _ => True) (pCfg M T fam spec h ζ x)

end Turn

end PCMMassGap
