-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitAd30B
import Mathlib

/-!
# Section 3, the canonical orbit: spin symmetry of the anchored vertex

If the coarse spins are multiplied by fixed group elements on both sides, and the fluctuation is turned by the adjoint action of
the left factor, then every row is conjugated by the left factor and the anchored vertex does not change. The left factor
one gives the invariance under right translations, which is the choice of a reference spin.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

/-! ### 1. Bounded matrices -/

/-- Uniformly bounded entries. -/
def MB {ι : Type} {N : ℕ} (W : ι → Matrix (Fin N) (Fin N) ℂ) : Prop := ∃ C : ℝ, ∀ i k, |matCoord (W i) k| ≤ C

namespace MB

variable {ι κ : Type} {N : ℕ} {W W' : ι → Matrix (Fin N) (Fin N) ℂ}

lemma const (A : Matrix (Fin N) (Fin N) ℂ) : MB fun _ : ι => A :=
  let ⟨c, hc⟩ := exists_matCoord_bdd A; ⟨c, fun _ k => hc k⟩

lemma comp (h : MB W) (θ : κ → ι) : MB fun k => W (θ k) := let ⟨C, hC⟩ := h; ⟨C, fun i k => hC _ k⟩

lemma add (h : MB W) (h' : MB W') : MB fun i => W i + W' i :=
  let ⟨C, hC⟩ := h; let ⟨C', hC'⟩ := h'
  ⟨C + C', fun i k => by rw [UM.matCoord_add]; exact (abs_add_le _ _).trans (add_le_add (hC i k) (hC' i k))⟩

lemma smul (c : ℝ) (h : MB W) : MB fun i => (c : ℂ) • W i :=
  let ⟨C, hC⟩ := h
  ⟨|c| * C, fun i k => by rw [UM.matCoord_smul, abs_mul]; exact mul_le_mul_of_nonneg_left (hC i k) (abs_nonneg _)⟩

lemma sub (h : MB W) (h' : MB W') : MB fun i => W i - W' i := by
  obtain ⟨C, hC⟩ := h; obtain ⟨C', hC'⟩ := h'
  exact ⟨C + C', fun i k => by rw [UM.matCoord_sub]; exact (abs_sub _ _).trans (add_le_add (hC i k) (hC' i k))⟩

lemma mul (h : MB W) (h' : MB W') : MB fun i => W i * W' i :=
  let ⟨_, hC⟩ := h; let ⟨_, hC'⟩ := h'; ⟨_, fun i k => matCoord_mul_bdd (hC i) (hC' i) k⟩

lemma conjTranspose (h : MB W) : MB fun i => (W i)ᴴ := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun i => ?_⟩
  rintro ⟨a, b, t⟩
  rw [UM.matCoord_conjTranspose]
  have := hC i (b, a, t)
  cases t <;> simpa using this

lemma fsum (S : Finset κ) {W : κ → ι → Matrix (Fin N) (Fin N) ℂ} (h : ∀ k ∈ S, MB (W k)) :
    MB fun i => ∑ k ∈ S, W k i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | insert k S hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k S)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma ksM {a : ι → κ → ℝ} {K : ℝ} (ha : RowB a K) {W : ι → κ → Matrix (Fin N) (Fin N) ℂ}
    (h : ∃ C : ℝ, ∀ i j k, |matCoord (W i j) k| ≤ C) : MB fun i => PCMMassGap.ksM (a i) (W i) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨K * |C|, fun i k => ?_⟩
  rw [matCoord_ksM]
  exact ha.abs_tsum_le i (abs_nonneg C) fun j => (hC i j k).trans (le_abs_self C)

lemma frobInner (A : Matrix (Fin N) (Fin N) ℂ) (h : MB W) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, |PCMMassGap.frobInner A (W i)| ≤ C := by
  obtain ⟨C, hC⟩ := h
  refine ⟨∑ k, |matCoord A k| * |C|, Finset.sum_nonneg fun k _ => by positivity, fun i => ?_⟩
  rw [UM.frobInner_eq_matCoord]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((hC i k).trans (le_abs_self C)) (abs_nonneg _)

end MB

section TwoSided

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ : ℝ} (h : ℕ)
  {u w : M.G} {ζ ζ' : Leg M.dim → ℝ}

/-- The coarse spins are multiplied by `u` and `w`, the fluctuation is turned by `u`. -/
structure TwoSided (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (u w : M.G)
    (ζ ζ' : Leg M.dim → ℝ) : Prop where
  c : ∀ Y, pV M T ζ' Y = M.ρ u * pV M T ζ Y * M.ρ w
  f : ∀ x a, ζ' (.inr (x, a)) = adAct T u (fun b => ζ (.inr (x, b))) a

lemma orb_rho_mul_star (u : M.G) : M.ρ u * (M.ρ u)ᴴ = 1 := mul_rho_conjTranspose_oc M u

omit [NeZero L] in
lemma pV_unitary (hT : IsLieFrame M T) (ζ : Leg M.dim → ℝ) (Y : LatticeSite) : (pV M T ζ Y)ᴴ * pV M T ζ Y = 1 := by
  unfold pV; rw [← hT.rho_expG_eq]; exact M.ρ_unitary _

omit [NeZero L] in
lemma mb_pV (hT : IsLieFrame M T) (ζ : Leg M.dim → ℝ) : MB (pV M T ζ) :=
  ⟨M.repDim, fun Y k => matCoord_unitary (pV_unitary hT ζ Y) k⟩

lemma mb_pQ (hT : IsLieFrame M T) (ζ : Leg M.dim → ℝ) : MB (pQ M T fam spec h ζ) := by
  refine ⟨M.repDim, fun y k => matCoord_unitary ?_ k⟩
  rw [← pG_rho h hT]; exact M.ρ_unitary _

lemma mb_pCoarse (hT : IsLieFrame M T) (ζ : Leg M.dim → ℝ) (g : Fin 8) (e : Fin 4) :
    MB (pCoarse M T fam h ζ g e) := by
  obtain ⟨C, hC⟩ := mb_pV hT ζ
  exact (MB.ksM (X_rowB fam (h + 1) e) ⟨C, fun _ Z k => hC (tC g Z) k⟩).smul _

lemma mb_pResF (hT : IsLieFrame M T) (ζ : Leg M.dim → ℝ) {q : LatticeSite → MatM M} (hq : MB q) (g : Fin 8)
    (e : Fin 4) : MB (pResF M T fam h ζ q g e) := by
  obtain ⟨C, hC⟩ := hq
  have h1 : MB (pFine M fam h q g e) :=
    (MB.ksM (X_rowB fam h e) ⟨C, fun _ y k => hC (tF L g y) k⟩).smul _
  have h2 : MB (pNu M T fam h ζ g e) := MB.fsum Finset.univ fun e' _ => by
    obtain ⟨C', hC'⟩ := mb_pCoarse (fam := fam) h hT ζ g e'
    exact MB.ksM (M_rowB fam h e e') ⟨C', fun _ Z k => hC' Z k⟩
  exact (h1.sub h2).mul ((mb_pV hT ζ).conjTranspose.comp fun x => blk L (tF L g x))

omit [NeZero L] in
lemma mb_pProj (q : LatticeSite → MatM M) : MB (pProj M spec q) :=
  ⟨M.repDim, fun Y k => matCoord_unitary (M.ρ_unitary _) k⟩

lemma mb_pResO (hT : IsLieFrame M T) (ζ : Leg M.dim → ℝ) (q : LatticeSite → MatM M) (g : Fin 8) :
    MB (pResO M T fam spec h ζ q g) := by
  have h2 : MB (pW M T fam h ζ g) := MB.fsum Finset.univ fun e' _ => by
    obtain ⟨C', hC'⟩ := mb_pCoarse (fam := fam) h hT ζ g e'
    exact MB.ksM (X_colB fam (h + 1) e') ⟨C', fun _ Z k => hC' Z k⟩
  exact ((((mb_pV hT ζ).comp fun Y => tC g Y).sub ((mb_pProj q).comp fun Y => tC g Y)).smul _ |>.sub h2).mul
    ((mb_pV hT ζ).conjTranspose.comp fun Y => tC g Y)

/-! ### 2. The rows -/

lemma tsCoarse (hT : IsLieFrame M T) (H : TwoSided T u w ζ ζ') (g : Fin 8) (e : Fin 4) (Y : LatticeSite) :
    pCoarse M T fam h ζ' g e Y = M.ρ u * pCoarse M T fam h ζ g e Y * M.ρ w := by
  obtain ⟨C, hC⟩ := mb_pV hT ζ
  unfold pCoarse
  simp only [H.c]
  rw [ksM_two_sided ((X_rowB fam (h + 1) e).summable Y) (fun Z k => hC (tC g Z) k), Matrix.mul_smul,
    Matrix.smul_mul]

lemma tsNu (hT : IsLieFrame M T) (H : TwoSided T u w ζ ζ') (g : Fin 8) (e : Fin 4) (x : LatticeSite) :
    pNu M T fam h ζ' g e x = M.ρ u * pNu M T fam h ζ g e x * M.ρ w := by
  unfold pNu
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun e' _ => ?_
  obtain ⟨C, hC⟩ := mb_pCoarse (fam := fam) h hT ζ g e'
  simp only [tsCoarse h hT H]
  exact ksM_two_sided ((M_rowB fam h e e').summable x) hC _ _

lemma tsW (hT : IsLieFrame M T) (H : TwoSided T u w ζ ζ') (g : Fin 8) (Y : LatticeSite) :
    pW M T fam h ζ' g Y = M.ρ u * pW M T fam h ζ g Y * M.ρ w := by
  unfold pW
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun e' _ => ?_
  obtain ⟨C, hC⟩ := mb_pCoarse (fam := fam) h hT ζ g e'
  simp only [tsCoarse h hT H]
  exact ksM_two_sided ((X_colB fam (h + 1) e').summable Y) hC _ _

variable {q q' : LatticeSite → MatM M}

lemma tsFine (hq : ∀ y, q' y = M.ρ u * q y * M.ρ w) (hb : MB q) (g : Fin 8) (e : Fin 4) (x : LatticeSite) :
    pFine M fam h q' g e x = M.ρ u * pFine M fam h q g e x * M.ρ w := by
  obtain ⟨C, hC⟩ := hb
  unfold pFine
  simp only [hq]
  rw [ksM_two_sided ((X_rowB fam h e).summable x) (fun y k => hC (tF L g y) k), Matrix.mul_smul, Matrix.smul_mul]

lemma row_conj (U V W A B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hW : W * Wᴴ = 1) :
    (U * A * W - U * B * W) * (U * V * W)ᴴ = U * ((A - B) * Vᴴ) * Uᴴ := by
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc _ = U * (A - B) * (W * Wᴴ) * Vᴴ * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hW, Matrix.mul_one]; simp only [Matrix.mul_assoc]

lemma tsResF (hT : IsLieFrame M T) (H : TwoSided T u w ζ ζ') (hq : ∀ y, q' y = M.ρ u * q y * M.ρ w) (hb : MB q)
    (g : Fin 8) (e : Fin 4) (x : LatticeSite) :
    pResF M T fam h ζ' q' g e x = M.ρ u * pResF M T fam h ζ q g e x * (M.ρ u)ᴴ := by
  unfold pResF
  rw [tsFine h hq hb, tsNu h hT H, H.c]
  exact row_conj _ _ _ _ _ (orb_rho_mul_star w)

omit [NeZero L] in
lemma tsMean (hq : ∀ y, q' y = M.ρ u * q y * M.ρ w) (Y : LatticeSite) :
    pMean M spec q' Y = M.ρ u * pMean M spec q Y * M.ρ w := by
  unfold pMean
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by rw [hq, Matrix.mul_smul, Matrix.smul_mul]

/-- The projection is equivariant inside the tube. -/
lemma proj_two_sided (spec : GroupObsSpec M L) {A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (hA : ∃ g : M.G, frobNormSq (A - M.ρ g) < spec.δ ^ 2) (u w : M.G) :
    spec.proj (M.ρ u * A * M.ρ w) = u * spec.proj A * w := by
  have hd : ∀ g : M.G, frobNormSq (M.ρ u * A * M.ρ w - M.ρ (u * g * w)) = frobNormSq (A - M.ρ g) := fun g => by
    rw [map_mul, map_mul, ← Matrix.sub_mul, ← Matrix.mul_sub]
    exact frobInner_two_sided _ _ _ _ (M.ρ_unitary u) (orb_rho_mul_star w)
  have hA' : ∃ g : M.G, frobNormSq (M.ρ u * A * M.ρ w - M.ρ g) < spec.δ ^ 2 := by
    obtain ⟨g, hg⟩ := hA; exact ⟨u * g * w, by rw [hd]; exact hg⟩
  refine spec.proj_unique _ hA' _ _ (spec.proj_nearest _ hA') fun g => ?_
  have h1 : g = u * (u⁻¹ * g * w⁻¹) * w := by group
  rw [hd, h1, hd]
  exact spec.proj_nearest _ hA _

lemma tsProj (hq : ∀ y, q' y = M.ρ u * q y * M.ρ w) {Y : LatticeSite}
    (htube : ∃ g : M.G, frobNormSq (pMean M spec q Y - M.ρ g) < spec.δ ^ 2) :
    pProj M spec q' Y = M.ρ u * pProj M spec q Y * M.ρ w := by
  unfold pProj
  rw [tsMean hq, proj_two_sided spec htube, map_mul, map_mul]

lemma tsResO (hT : IsLieFrame M T) (H : TwoSided T u w ζ ζ') (hq : ∀ y, q' y = M.ρ u * q y * M.ρ w)
    (htube : ∀ Y, ∃ g : M.G, frobNormSq (pMean M spec q Y - M.ρ g) < spec.δ ^ 2) (g : Fin 8) (Y : LatticeSite) :
    pResO M T fam spec h ζ' q' g Y = M.ρ u * pResO M T fam spec h ζ q g Y * (M.ρ u)ᴴ := by
  unfold pResO
  rw [tsProj hq (htube _), tsW h hT H, H.c, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.smul_mul,
    ← Matrix.mul_smul]
  exact row_conj _ _ _ _ _ (orb_rho_mul_star w)

omit [NeZero L] in
lemma tsBase (H : TwoSided T u w ζ ζ') (y : LatticeSite) :
    pBase M T L ζ' y = M.ρ u * pBase M T L ζ y * M.ρ w := H.c _

omit [NeZero L] in
lemma mb_pBase (hT : IsLieFrame M T) (ζ : Leg M.dim → ℝ) : MB (pBase M T L ζ) := (mb_pV hT ζ).comp fun x => blk L x

lemma tube_base (hT : IsLieFrame M T) (ζ : Leg M.dim → ℝ) (Y : LatticeSite) :
    ∃ g : M.G, frobNormSq (pMean M spec (pBase M T L ζ) Y - M.ρ g) < spec.δ ^ 2 := by
  refine ⟨expG M T fun a => ζ (.inl (Y, a)), ?_⟩
  have h1 : pMean M spec (pBase M T L ζ) Y = pV M T ζ Y := by
    unfold pMean pBase
    simp only [blk_bSite]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, spec.hb_sum, Complex.ofReal_one, one_smul]
  have h2 : M.ρ (expG M T fun a => ζ (.inl (Y, a))) = pV M T ζ Y := hT.rho_expG_eq _
  rw [h1, h2, sub_self]
  have h3 : frobNormSq (0 : MatM M) = 0 := by unfold frobNormSq frobInner; simp
  rw [h3]; exact pow_pos spec.hδ_pos 2

/-! ### 3. Predicted angles and fine spins -/

lemma tsAffF (hT : IsLieFrame M T) (H : TwoSided T u w ζ ζ') (g : Fin 8) (e : Fin 4) (x : LatticeSite)
    (a : Fin M.dim) : pAffF M T fam h ζ' g e x a = adAct T u (pAffF M T fam h ζ g e x) a := by
  unfold pAffF
  rw [tsResF h hT H (tsBase H) (mb_pBase hT ζ), frobInner_conj hT]

lemma tsAffO (hT : IsLieFrame M T) (H : TwoSided T u w ζ ζ') (g : Fin 8) (Y : LatticeSite)
    (a : Fin M.dim) : pAffO M T fam spec h ζ' g Y a = adAct T u (pAffO M T fam spec h ζ g Y) a := by
  unfold pAffO
  rw [tsResO h hT H (tsBase H) (tube_base hT ζ), frobInner_conj hT]

lemma bd_affF (hT : IsLieFrame M T) (ζ : Leg M.dim → ℝ) (g : Fin 8) (e : Fin 4) (a : Fin M.dim) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |pAffF M T fam h ζ g e x a| ≤ C :=
  (mb_pResF h hT ζ (mb_pBase hT ζ) g e).frobInner (T a)

lemma bd_affO (hT : IsLieFrame M T) (ζ : Leg M.dim → ℝ) (g : Fin 8) (a : Fin M.dim) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y, |pAffO M T fam spec h ζ g Y a| ≤ C :=
  (mb_pResO h hT ζ (pBase M T L ζ) g).frobInner (T a)

lemma tsGrad (hT : IsLieFrame M T) (H : TwoSided T u w ζ ζ') (x : LatticeSite) (a : Fin M.dim) :
    pGrad M T fam spec h ζ' x a = adAct T u (pGrad M T fam spec h ζ x) a := by
  have hs : ∀ (g : Fin 8) (e : Fin 4) (b : Fin M.dim), Summable fun y =>
      fam.X_ker h (e, y) (tF L (gInv g) x) * pAffF M T fam h ζ g e y b := fun g e b => by
    obtain ⟨C, _, hC⟩ := bd_affF (fam := fam) h hT ζ g e b
    exact (X_colB fam h e).summable_mul (tF L (gInv g) x) hC
  have e1 : adAct T u (pGrad M T fam spec h ζ x) a =
      StepModel.rowWeight * (∑ g : Fin 8, ∑ e : Fin 4, ∑' y : LatticeSite,
        adAct T u (fun b => fam.X_ker h (e, y) (tF L (gInv g) x) * pAffF M T fam h ζ g e y b) a) -
      StepModel.rowWeight * ∑ g : Fin 8, adAct T u (fun b => blockAvgKernel smoothL5Profile1D L (blk L x) x *
        pAffO M T fam spec h ζ g (tC (gInv g) (blk L x)) b) a := by
    have e2 : pGrad M T fam spec h ζ x = fun b =>
        (StepModel.rowWeight * ∑ g : Fin 8, ∑ e : Fin 4, ∑' y : LatticeSite,
          fam.X_ker h (e, y) (tF L (gInv g) x) * pAffF M T fam h ζ g e y b) +
        (-StepModel.rowWeight) * ∑ g : Fin 8, blockAvgKernel smoothL5Profile1D L (blk L x) x *
          pAffO M T fam spec h ζ g (tC (gInv g) (blk L x)) b := by
      funext b; unfold pGrad; ring
    rw [e2, adAct_add, adAct_smul, adAct_smul, adAct_sum, adAct_sum]
    simp only [adAct_sum]
    have e3 : ∀ (g : Fin 8) (e : Fin 4), adAct T u (fun b => ∑' y : LatticeSite,
        fam.X_ker h (e, y) (tF L (gInv g) x) * pAffF M T fam h ζ g e y b) a =
        ∑' y : LatticeSite, adAct T u (fun b => fam.X_ker h (e, y) (tF L (gInv g) x) *
          pAffF M T fam h ζ g e y b) a := fun g e => adAct_tsum u _ (hs g e) a
    simp only [e3]; ring
  rw [e1]
  simp only [adAct_smul]
  unfold pGrad
  simp only [tsAffF h hT H, tsAffO h hT H]

lemma bd_grad (hT : IsLieFrame M T) (hL : 6 ≤ L) (ζ : Leg M.dim → ℝ) (a : Fin M.dim) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |pGrad M T fam spec h ζ x a| ≤ C := by
  choose C₁ hC₁0 hC₁ using fun p : Fin 8 × Fin 4 => bd_affF (fam := fam) h hT ζ p.1 p.2 a
  choose C₂ hC₂0 hC₂ using fun g : Fin 8 => bd_affO (fam := fam) (spec := spec) h hT ζ g a
  have hK : 0 ≤ rowConst fam.m_op fam.C_M := (X_rowB fam h 0).nonneg 0
  refine ⟨|StepModel.rowWeight| * (∑ g : Fin 8, ∑ e : Fin 4, rowConst fam.m_op fam.C_M * C₁ (g, e)) +
    |StepModel.rowWeight| * ∑ g : Fin 8, 1 * C₂ g, add_nonneg (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun g _ =>
      Finset.sum_nonneg fun e _ => mul_nonneg hK (hC₁0 _))) (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun g _ =>
        mul_nonneg zero_le_one (hC₂0 _))), fun x => ?_⟩
  unfold pGrad
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_))
    exact (X_colB fam h e).abs_tsum_le (tF L (gInv g) x) (hC₁0 _) (hC₁ (g, e))
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (blockAvgKernel_le_one hL x) (hC₂ g _) (abs_nonneg _) zero_le_one

lemma tsMu (H₀ : StepCtx M T L fam spec τ) (H : TwoSided T u w ζ ζ') (x : LatticeSite) (a : Fin M.dim) :
    pMu M T fam spec h ζ' x a = adAct T u (pMu M T fam spec h ζ x) a := by
  obtain ⟨K, hK⟩ := C_rowB h H₀
  have hs : ∀ b, Summable fun y => fam.C_ker h x y * pGrad M T fam spec h ζ y b := fun b => by
    obtain ⟨C, _, hC⟩ := bd_grad (fam := fam) (spec := spec) h H₀.frame H₀.six ζ b
    exact hK.summable_mul x hC
  have e2 : pMu M T fam spec h ζ x = fun b => (-1) * ∑' y, fam.C_ker h x y * pGrad M T fam spec h ζ y b := by
    funext b; unfold pMu; ring
  rw [e2, adAct_smul, adAct_tsum u _ hs]
  simp only [adAct_smul]
  unfold pMu
  simp only [tsGrad h H₀.frame H]
  ring

lemma bd_mu (H₀ : StepCtx M T L fam spec τ) (ζ : Leg M.dim → ℝ) (a : Fin M.dim) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |pMu M T fam spec h ζ x a| ≤ C := by
  obtain ⟨K, hK⟩ := C_rowB h H₀
  obtain ⟨C, hC0, hC⟩ := bd_grad (fam := fam) (spec := spec) h H₀.frame H₀.six ζ a
  refine ⟨K * C, mul_nonneg (hK.nonneg 0) hC0, fun x => ?_⟩
  unfold pMu
  rw [abs_neg]
  exact hK.abs_tsum_le x hC0 hC

lemma tsAng (H₀ : StepCtx M T L fam spec τ) (H : TwoSided T u w ζ ζ') (x : LatticeSite) :
    pAng M T fam spec h ζ' x = adAct T u (pAng M T fam spec h ζ x) := by
  funext a
  have e : pAng M T fam spec h ζ x = fun b => pMu M T fam spec h ζ x b + ζ (.inr (x, b)) := rfl
  rw [e, adAct_add, ← H.f, ← tsMu h H₀ H]
  rfl

lemma tsQ (H₀ : StepCtx M T L fam spec τ) (H : TwoSided T u w ζ ζ') (x : LatticeSite) :
    pQ M T fam spec h ζ' x = M.ρ u * pQ M T fam spec h ζ x * M.ρ w := by
  unfold pQ
  rw [tsAng h H₀ H, expMat_adAct H₀.frame, H.c]
  calc _ = M.ρ u * expMat T (pAng M T fam spec h ζ x) * ((M.ρ u)ᴴ * M.ρ u) * pV M T ζ (blk L x) * M.ρ w := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [M.ρ_unitary u, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-! ### 4. The vertices -/

lemma tsLinF {ξ ξ' : LatticeSite → Fin M.dim → ℝ} (hξ : ∀ y, ξ' y = adAct T u (ξ y))
    (hb : ∀ a, ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |ξ y a| ≤ C) (g : Fin 8) (e : Fin 4) (x : LatticeSite) (a : Fin M.dim) :
    pLinF M fam h ξ' g e x a = adAct T u (pLinF M fam h ξ g e x) a := by
  have e2 : pLinF M fam h ξ g e x = fun b => StepModel.rowWeight * ∑' y, fam.X_ker h (e, x) y * ξ (tF L g y) b := rfl
  rw [e2, adAct_smul, adAct_tsum u _ fun b => by
    obtain ⟨C, _, hC⟩ := hb b
    exact (X_rowB fam h e).summable_mul x fun y => hC _]
  simp only [adAct_smul]
  unfold pLinF
  simp only [hξ]

omit [NeZero L] in
lemma tsLinO {ξ ξ' : LatticeSite → Fin M.dim → ℝ} (hξ : ∀ y, ξ' y = adAct T u (ξ y)) (g : Fin 8)
    (Y : LatticeSite) (a : Fin M.dim) : pLinO M L ξ' g Y a = adAct T u (pLinO M L ξ g Y) a := by
  have e2 : pLinO M L ξ g Y = fun b => (-StepModel.rowWeight) *
      ∑ p : Fin L × Fin L, smoothL5BumpWeight L p * ξ (bSite L (tC g Y) p) b := by
    funext b; unfold pLinO; ring
  rw [e2, adAct_smul, adAct_sum]
  simp only [adAct_smul]
  unfold pLinO
  simp only [hξ]; ring

lemma sq_sum_ad (hT : IsLieFrame M T) (x y : Fin M.dim → ℝ) :
    ∑ a, (adAct T u x a + adAct T u y a) ^ 2 = ∑ a, (x a + y a) ^ 2 := by
  have h1 := sum_adAct_mul hT u (fun b => x b + y b) fun b => x b + y b
  simp only [adAct_add] at h1
  simp only [sq]; exact h1

lemma frobNormSq_conj (u : M.G) (R : MatM M) : frobNormSq (M.ρ u * R * (M.ρ u)ᴴ) = frobNormSq R :=
  frobInner_two_sided _ _ _ _ (M.ρ_unitary u) (by rw [Matrix.conjTranspose_conjTranspose]; exact M.ρ_unitary u)

lemma bd_ang (H₀ : StepCtx M T L fam spec τ) (hζ : ∃ R : ℝ, ∀ x, |ζ x| ≤ R) (a : Fin M.dim) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |pAng M T fam spec h ζ x a| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := bd_mu (fam := fam) (spec := spec) h H₀ ζ a
  obtain ⟨R, hR⟩ := hζ
  exact ⟨C + |R|, by positivity, fun x => (abs_add_le _ _).trans
    (add_le_add (hC x) ((hR _).trans (le_abs_self R)))⟩

lemma tsEF (H₀ : StepCtx M T L fam spec τ) (H : TwoSided T u w ζ ζ') (hζ : ∃ R : ℝ, ∀ x, |ζ x| ≤ R) (g : Fin 8)
    (e : Fin 4) (x : LatticeSite) : pEF M T fam spec h ζ' g e x = pEF M T fam spec h ζ g e x := by
  unfold pEF
  rw [tsResF h H₀.frame H (tsQ h H₀ H) (mb_pQ h H₀.frame ζ), frobNormSq_conj]
  simp only [tsLinF h (fun y => tsAng h H₀ H y) (bd_ang h H₀ hζ), tsAffF h H₀.frame H,
    tsLinF h (fun y => funext (tsMu h H₀ H y)) (bd_mu h H₀ ζ), sq_sum_ad H₀.frame]

lemma tsEO (H₀ : StepCtx M T L fam spec τ) (H : TwoSided T u w ζ ζ')
    (htube : ∀ Y, ∃ g : M.G, frobNormSq (pMean M spec (pQ M T fam spec h ζ) Y - M.ρ g) < spec.δ ^ 2) (g : Fin 8)
    (Y : LatticeSite) : pEO M T fam spec h ζ' g Y = pEO M T fam spec h ζ g Y := by
  unfold pEO
  rw [tsResO h H₀.frame H (tsQ h H₀ H) htube, frobNormSq_conj]
  simp only [tsLinO (fun y => tsAng h H₀ H y), tsAffO h H₀.frame H,
    tsLinO (fun y => funext (tsMu h H₀ H y)), sq_sum_ad H₀.frame]

lemma tsEC (H₀ : StepCtx M T L fam spec τ) (H : TwoSided T u w ζ ζ')
    (htube : ∀ Y, ∃ g : M.G, frobNormSq (pMean M spec (pQ M T fam spec h ζ) Y - M.ρ g) < spec.δ ^ 2) (g : Fin 8)
    (e : Fin 4) (Y : LatticeSite) : pEC M T fam spec h ζ' g e Y = pEC M T fam spec h ζ g e Y := by
  have hb : MB fun Z => ((StepModel.rowWeight : ℝ) : ℂ) • (pMean M spec (pQ M T fam spec h ζ) (tC g Z) -
      pProj M spec (pQ M T fam spec h ζ) (tC g Z)) := by
    have h1 : MB (pMean M spec (pQ M T fam spec h ζ)) :=
      MB.fsum Finset.univ fun p _ => ((mb_pQ h H₀.frame ζ).comp fun Y => bSite L Y p).smul _
    exact ((h1.sub (mb_pProj _)).comp fun Z => tC g Z).smul _
  obtain ⟨C, hC⟩ := hb
  unfold pEC
  have h1 : ∀ Z, ((StepModel.rowWeight : ℝ) : ℂ) • (pMean M spec (pQ M T fam spec h ζ') (tC g Z) -
      pProj M spec (pQ M T fam spec h ζ') (tC g Z)) = M.ρ u * (((StepModel.rowWeight : ℝ) : ℂ) •
        (pMean M spec (pQ M T fam spec h ζ) (tC g Z) - pProj M spec (pQ M T fam spec h ζ) (tC g Z))) * M.ρ w :=
    fun Z => by
      rw [tsMean (tsQ h H₀ H), tsProj (tsQ h H₀ H) (htube _), ← Matrix.sub_mul, ← Matrix.mul_sub,
        ← Matrix.smul_mul, ← Matrix.mul_smul]
  simp only [h1]
  rw [ksM_two_sided ((X_rowB fam (h + 1) e).summable Y) hC, tsCoarse h H₀.frame H]
  exact frobInner_two_sided _ _ _ _ (M.ρ_unitary u) (orb_rho_mul_star w)

end TwoSided

end PCMMassGap
