-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededCoreJetZone30B
public import PCMMassGap.Proofs.SectionThreeGasSeededAtt30B
import Mathlib

/-!
# Section 3, families with seeds: the energy rows near the pattern along moved output spins

The fine spins near the pattern are held fixed and the output spins move. Then each row is a polynomial of the moved spins, with
derivatives that cost a power of one large number `Λ`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology Matrix.Norms.Frobenius
open MeasureTheory Classical

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m]

/-- The value of a case distinction does not depend on the way in which the condition is decided. -/
lemma seej_if {P : Prop} {d d' : Decidable P} {a a' b : ℝ} (h : a = a') : @ite ℝ P d a b = @ite ℝ P d' a' b := by
  subst h; congr

/-- The situation of the core factor: output spins that move along `v`, fine spins `q θ` that are fixed near the pattern, and a number
`Λ` that is larger than all constants. -/
structure SeejCtx (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (Λ : ℝ) (Pt : Finset (Seed m 𝒟.L)) (X : Finset (TorusSite m))
    (V : TorusConfig M m) {r : ℕ} (v : Fin r → TorusSite m → Fin M.dim → ℝ) (u : TorusConfig M (m * 𝒟.L))
    (q : (Fin r → ℝ) → TorusConfig M (m * 𝒟.L)) : Prop where
  sc : exa_Scales 𝒟
  maskR : ∀ k : ℕ, 𝒟.R / 4 ≤ k → 2 * Real.sqrt (M.repDim : ℝ) ≤ 𝒟.t * Real.exp ((k : ℝ) / maskLen 𝒟.fam)
  two : 2 ≤ Λ
  op : opC 𝒟.fam ≤ Λ
  opL : opC 𝒟.fam * 𝒟.L ≤ Λ
  rep : Real.sqrt M.repDim ≤ Λ
  dir0 : 0 ≤ 𝒟.d0
  dir : 𝒟.d0 * 𝒟.t * Real.sqrt (8 / 𝒟.fam.c0) ≤ Λ
  card : 32 * (Pt.card * (2 * (24 * 𝒟.R) + 6 * 𝒟.L + 1) ^ 2 : ℝ) ≤ Λ
  small : ∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), SmallOnTorus M m (4 * 𝒟.t') X (moveCfg M 𝒟.T v θ V)
  fixed : ∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), ∀ x, 𝒟.near m Pt 24 {x} → q θ x = u x
  sub : ∀ x, 𝒟.near m Pt 24 {x} → ∀ Y, torusSiteDist m (blockOfFine m 𝒟.L x) Y ≤ 𝒟.R' / 2 → Y ∈ X
  rho : ∀ Y ∈ X, SeejTame Λ 1 fun θ : Fin r → ℝ => M.ρ (moveCfg M 𝒟.T v θ V Y)

namespace SeejCtx

variable {Λ : ℝ} {Pt : Finset (Seed m 𝒟.L)} {X : Finset (TorusSite m)} {V : TorusConfig M m} {r : ℕ}
  {v : Fin r → TorusSite m → Fin M.dim → ℝ} {u : TorusConfig M (m * 𝒟.L)} {q : (Fin r → ℝ) → TorusConfig M (m * 𝒟.L)}
  (C : SeejCtx 𝒟 m Λ Pt X V v u q)
include C

lemma one : 1 ≤ Λ := by linarith [C.two]

lemma pos : 0 ≤ Λ := by linarith [C.two]

/-- The fixed spins, with the zones as natural numbers. -/
lemma fix : ∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), ∀ (k : ℕ) (x), k ≤ 24 → SeejNear 𝒟 m Pt k x → q θ x = u x := by
  filter_upwards [C.fixed] with θ hθ k x hk hx
  refine hθ x ?_
  have h1 := seej_mono hk hx
  unfold SeejNear at h1
  exact_mod_cast h1

/-! ### Stacks -/

lemma coarse {E : CoarseRow m} {k : ℕ} (hk : k ≤ 23)
    (h : SeejNear 𝒟 m Pt k (blockCorner m 𝒟.L (coarseTurn m E.1 E.2.2))) :
    SeejTame Λ 2 fun θ : Fin r → ℝ => 𝒟.model.coarseStack m (moveCfg M 𝒟.T v θ V) E := by
  refine SeejTame.smul_mat C.one StepModel.rowWeight (by
    rw [abs_of_pos StepModel.rowWeight_pos]; exact StepModel.rowWeight_le_one) ?_
  refine SeejTame.sum_mat (n := 1) (k := 1) C.one (fun Z => 𝒟.model.kerX' m E.2 Z)
    ((𝒟.model.kerX'_row m E.2).trans (by rw [pow_one]; exact C.op)) fun Z hZ => ?_
  exact C.rho _ (seej_mem0 C.sub (by omega) (seej_kerX' (i := E.2.1) (Z := E.2.2) C.sc h hZ))

lemma zeta {E : CoarseRow m} {k : ℕ} (hk : k ≤ 23)
    (h : SeejNear 𝒟 m Pt k (blockCorner m 𝒟.L (coarseTurn m E.1 E.2.2))) :
    SeejTame Λ 2 fun θ : Fin r → ℝ => 𝒟.model.zeta m (4 * 𝒟.t') (moveCfg M 𝒟.T v θ V) E := by
  refine (C.coarse hk h).congr ?_
  filter_upwards [C.small] with θ hθ
  exact (seej_zeta_eq C.sc C.sub (by omega) hθ h 0).1

lemma nu {f : FineRow m 𝒟.L} {k : ℕ} (hk : k ≤ 21) (h : SeejNear 𝒟 m Pt k (fineTurn m 𝒟.L f.1 f.2.2)) :
    SeejTame Λ 3 fun θ : Fin r → ℝ => 𝒟.model.nuOf m (𝒟.model.zeta m (4 * 𝒟.t') (moveCfg M 𝒟.T v θ V)) f :=
  SeejTame.sum_mat (n := 2) (k := 1) C.one (fun E => 𝒟.model.kerMf m f.2 E)
    ((𝒟.model.kerMf_row_one m f.2).trans (by rw [pow_one]; exact C.op)) fun E hE =>
      C.zeta (E := (f.1, E)) (k := k + 2) (by omega) (seej_kerMf (i := f.2.1) (y := f.2.2) (j := E.1) (Y := E.2) C.sc h hE)

lemma w {o : ObsRow m} {k : ℕ} (hk : k ≤ 22) (h : SeejNear 𝒟 m Pt k (blockCorner m 𝒟.L (coarseTurn m o.1 o.2))) :
    SeejTame Λ 3 fun θ : Fin r → ℝ => 𝒟.model.wOf m (𝒟.model.zeta m (4 * 𝒟.t') (moveCfg M 𝒟.T v θ V)) o := by
  refine SeejTame.sum_mat (n := 2) (k := 1) C.one (fun E => 𝒟.model.kerMc m o.2 E) ?_ fun E hE =>
      C.zeta (E := (o.1, E)) (k := k + 1) (by omega) (seej_kerMc' (i := E.1) (Z := E.2) C.sc h hE)
  simp_rw [StepModel.kerMc_eq]
  exact (𝒟.model.kerX'_col m o.2).trans (by rw [pow_one]; exact C.op)

lemma fine_eq {f : FineRow m 𝒟.L} {k : ℕ} (hk : k ≤ 23) (h : SeejNear 𝒟 m Pt k (fineTurn m 𝒟.L f.1 f.2.2)) :
    ∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), 𝒟.model.fineStack m (q θ) f = 𝒟.model.fineStack m u f := by
  filter_upwards [C.fix] with θ hθ
  unfold StepModel.fineStack
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : 𝒟.model.kerX m f.2 y = 0
  · rw [hy]; simp
  · rw [hθ (k + 1) _ (by omega) (seej_kerX (i := f.2.1) (x := f.2.2) C.sc h hy)]

lemma fine_norm (f : FineRow m 𝒟.L) : ‖𝒟.model.fineStack m u f‖ ≤ Λ ^ 2 := by
  rw [seej_norm]
  refine (𝒟.model.fnorm_fineStack_le m u f).trans ?_
  rw [pow_two]
  exact mul_le_mul C.op C.rep (Real.sqrt_nonneg _) C.pos

lemma fine {f : FineRow m 𝒟.L} {k : ℕ} (hk : k ≤ 23) (h : SeejNear 𝒟 m Pt k (fineTurn m 𝒟.L f.1 f.2.2)) :
    SeejTame Λ 2 fun θ : Fin r → ℝ => 𝒟.model.fineStack m (q θ) f :=
  (SeejTame.const C.pos _ (C.fine_norm f)).congr (C.fine_eq hk h)

lemma center_eq (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) {Y : TorusSite m} {k : ℕ} (hk : k ≤ 23)
    (h : SeejNear 𝒟 m Pt k (blockCorner m 𝒟.L Y)) :
    ∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), 𝒟.model.obsCenter m (q θ) tag Y = 𝒟.model.obsCenter m u tag Y := by
  filter_upwards [C.fix] with θ hθ
  have h1 : readTorusBlock m 𝒟.L Y (q θ) = readTorusBlock m 𝒟.L Y u := by
    funext p
    rw [readTorusBlock_apply, readTorusBlock_apply,
      hθ (k + 1) _ (by omega) (seej_inBlock C.sc h (blockOf_blockPt Y p))]
  unfold StepModel.obsCenter StepModel.blockMean
  rw [h1]

lemma rho_norm (g : M.G) {n : ℕ} (hn : 1 ≤ n) : ‖M.ρ g‖ ≤ Λ ^ n := by
  rw [seej_norm, fnorm_rho]
  exact C.rep.trans (le_self_pow₀ C.one (by omega))

lemma obs (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) {o : ObsRow m} {k : ℕ} (hk : k ≤ 23)
    (h : SeejNear 𝒟 m Pt k (blockCorner m 𝒟.L (coarseTurn m o.1 o.2))) :
    SeejTame Λ 2 fun θ : Fin r → ℝ => 𝒟.model.obsStack m (moveCfg M 𝒟.T v θ V) (q θ) tag o := by
  have h1 := SeejTame.sub C.two (C.rho _ (seej_mem0 C.sub (by omega) h))
    (SeejTame.const C.pos (M.ρ (𝒟.model.obsCenter m u tag (coarseTurn m o.1 o.2))) (C.rho_norm _ le_rfl))
  have h2 := SeejTame.smul_mat C.one StepModel.rowWeight (by
    rw [abs_of_pos StepModel.rowWeight_pos]; exact StepModel.rowWeight_le_one) h1
  refine h2.congr ?_
  filter_upwards [C.center_eq tag hk h] with θ hθ
  unfold StepModel.obsStack
  rw [hθ]

/-- The adjoint of the rows. -/
lemma adj {n : ℕ} {A : (Fin r → ℝ) → FineRow m 𝒟.L → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    {B : (Fin r → ℝ) → ObsRow m → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {E : CoarseRow m}
    (hA : ∀ e, 𝒟.model.kerMf m e E.2 ≠ 0 → SeejTame Λ n fun θ => A θ (E.1, e))
    (hB : ∀ Y, 𝒟.model.kerMc m Y E.2 ≠ 0 → SeejTame Λ n fun θ => B θ (E.1, Y)) :
    SeejTame Λ (n + 2) fun θ => 𝒟.model.adjOf m (A θ) (B θ) E := by
  have h1 := SeejTame.sum_mat (k := 1) C.one (fun e => 𝒟.model.kerMf m e E.2)
    ((𝒟.model.kerMf_col m E.2).trans (by rw [pow_one]; exact C.opL)) hA
  have h2 := SeejTame.sum_mat (k := 1) C.one (fun Y => 𝒟.model.kerMc m Y E.2) (by
    simp_rw [StepModel.kerMc_eq]
    exact (𝒟.model.kerX'_row m E.2).trans (by rw [pow_one]; exact C.op)) hB
  exact SeejTame.add C.two h1 h2

lemma half {n : ℕ} {f : (Fin r → ℝ) → ℝ} (hf : SeejTame Λ n f) : SeejTame Λ n fun θ => f θ / 2 := by
  have h := SeejTame.smul_const C.one (1 / 2 : ℝ) (k := 0) (by rw [abs_of_pos (by norm_num)]; norm_num) hf
  refine h.congr (Filter.Eventually.of_forall fun θ => ?_)
  simp only [smul_eq_mul]; ring

/-! ### Rows -/

lemma energy (f : FineRow m 𝒟.L) :
    ‖𝒟.model.rowEnergy 𝒟.d0 𝒟.t ((f.2.1 : ℕ) < 2) (𝒟.model.fineMask m 𝒟.t u f) (𝒟.model.fineStack m u f)‖ ≤ Λ ^ 7 := by
  have hX : fnorm (𝒟.model.fineStack m u f) ≤ Λ ^ 2 := by rw [← seej_norm]; exact C.fine_norm f
  have hX0 := fnorm_nonneg (𝒟.model.fineStack m u f)
  have h1 := C.one
  have h4 : Λ ^ 4 ≤ Λ ^ 7 := pow_le_pow_right₀ h1 (by norm_num)
  have h40 : 0 ≤ Λ ^ 4 := by have := C.pos; positivity
  have hsq : |frobNormSq (𝒟.model.fineStack m u f) / 2| ≤ Λ ^ 7 := by
    rw [← fnorm_sq, abs_of_nonneg (by positivity)]
    have : fnorm (𝒟.model.fineStack m u f) ^ 2 ≤ Λ ^ 4 := (pow_le_pow_left₀ hX0 hX 2).trans (le_of_eq (by ring))
    linarith
  rw [Real.norm_eq_abs]
  unfold StepModel.rowEnergy
  split_ifs
  · exact hsq
  · have ht := C.sc.t_pos.le
    have hd := C.dir0
    have hrc : 𝒟.model.rowChord (𝒟.model.fineStack m u f) =
        Real.sqrt (8 / 𝒟.fam.c0) * fnorm (𝒟.model.fineStack m u f) := rfl
    rw [hrc, abs_of_nonneg (by positivity)]
    calc 𝒟.d0 * 𝒟.t * (Real.sqrt (8 / 𝒟.fam.c0) * fnorm (𝒟.model.fineStack m u f)) / 8
        ≤ 𝒟.d0 * 𝒟.t * (Real.sqrt (8 / 𝒟.fam.c0) * fnorm (𝒟.model.fineStack m u f)) :=
          div_le_self (by positivity) (by norm_num)
      _ = 𝒟.d0 * 𝒟.t * Real.sqrt (8 / 𝒟.fam.c0) * fnorm (𝒟.model.fineStack m u f) := by ring
      _ ≤ Λ * Λ ^ 2 := mul_le_mul C.dir hX hX0 C.pos
      _ = Λ ^ 3 := by ring
      _ ≤ Λ ^ 7 := pow_le_pow_right₀ h1 (by norm_num)
  · exact hsq
  · rw [abs_zero]; have := C.pos; positivity

lemma rowF {f : FineRow m 𝒟.L} {k : ℕ} (hk : k ≤ 21) (h : SeejNear 𝒟 m Pt k (fineTurn m 𝒟.L f.1 f.2.2)) :
    SeejTame Λ 10 fun θ : Fin r → ℝ => 𝒟.model.rowF m 𝒟.d0 𝒟.t (4 * 𝒟.t') (moveCfg M 𝒟.T v θ V) (q θ) f := by
  have hν := C.nu hk h
  have h1 := (C.energy f)
  have h2 := SeejTame.sub C.two (SeejTame.const C.pos _ h1)
    ((SeejTame.inner C.two hν (C.fine (by omega) h)).mono C.one (by norm_num : 3 + 2 + 1 ≤ 7))
  have h3 := (C.half (SeejTame.normSq C.two hν)).mono C.one (by norm_num : 3 + 3 + 1 ≤ 8)
  have h4 := (SeejTame.add C.two h2 h3).mono C.one (by norm_num : 7 + 1 + 1 ≤ 10)
  refine h4.congr ?_
  filter_upwards [C.fine_eq (by omega : k ≤ 23) h, C.fix] with θ hθ hθ'
  have hm : 𝒟.model.fineMask m 𝒟.t (q θ) f ↔ 𝒟.model.fineMask m 𝒟.t u f := by
    refine see_fineMask_congr m (by have := seej_LR C.sc; have := C.sc.L_ge; omega) C.maskR fun x hx => ?_
    exact hθ' (k + 1) x (by omega) (seej_step1 h (by rw [one_mul]; exact (Finset.mem_filter.mp hx).2))
  unfold StepModel.rowF
  simp only [hθ, hm]

lemma rowB (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) {o : ObsRow m} {k : ℕ} (hk : k ≤ 22)
    (h : SeejNear 𝒟 m Pt k (blockCorner m 𝒟.L (coarseTurn m o.1 o.2))) :
    SeejTame Λ 10 fun θ : Fin r → ℝ => 𝒟.model.rowB m (4 * 𝒟.t') (moveCfg M 𝒟.T v θ V) (q θ) tag o := by
  have h1 := SeejTame.sub C.two ((C.obs tag (by omega) h).mono C.one (by norm_num : 2 ≤ 3)) (C.w hk h)
  exact (C.half (SeejTame.normSq C.two h1)).mono C.one (by norm_num)

lemma rowC {E : CoarseRow m} {k : ℕ} (hk : k ≤ 23)
    (h : SeejNear 𝒟 m Pt k (blockCorner m 𝒟.L (coarseTurn m E.1 E.2.2))) :
    SeejTame Λ 10 fun θ : Fin r → ℝ => 𝒟.model.rowC m 𝒟.d0 (4 * 𝒟.t') (moveCfg M 𝒟.T v θ V) E := by
  have hc := C.coarse hk h
  have h1 := SeejTame.inner C.two hc hc
  have h2 := C.half (SeejTame.normSq C.two hc)
  have h3 := SeejTame.sub C.two (SeejTame.sub C.two h1 h2) (h2.mono C.one (Nat.le_succ _))
  refine (h3.mono C.one (by norm_num)).congr ?_
  filter_upwards [C.small] with θ hθ
  obtain ⟨h4, h5⟩ := seej_zeta_eq C.sc C.sub (by omega) hθ h 𝒟.d0
  unfold StepModel.rowC
  rw [h4, h5]

lemma rowU (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) {E : CoarseRow m} {k : ℕ} (hk : k ≤ 21)
    (h : SeejNear 𝒟 m Pt k (blockCorner m 𝒟.L (coarseTurn m E.1 E.2.2))) :
    SeejTame Λ 10 fun θ : Fin r → ℝ => 𝒟.model.rowU m (4 * 𝒟.t') (moveCfg M 𝒟.T v θ V) (q θ) tag E := by
  have h1 := C.adj (n := 2) (A := fun θ => 𝒟.model.fineStack m (q θ))
    (B := fun θ => 𝒟.model.obsStack m (moveCfg M 𝒟.T v θ V) (q θ) tag) (E := E)
    (fun e he => C.fine (f := (E.1, e)) (k := k + 2) (by omega)
      (seej_kerMf' (i := e.1) (y := e.2) (j := E.2.1) (Y := E.2.2) C.sc h he))
    (fun Y hY => C.obs tag (o := (E.1, Y)) (k := k + 1) (by omega) (seej_kerMc (i := E.2.1) (Z := E.2.2) C.sc h hY))
  have h2 := SeejTame.sub C.two h1 ((C.coarse (by omega) h).mono C.one (by norm_num : 2 ≤ 2 + 2))
  exact (SeejTame.inner C.two (C.zeta (by omega) h) h2).mono C.one (by norm_num)

lemma rowN {E : CoarseRow m} {k : ℕ} (hk : k ≤ 19)
    (h : SeejNear 𝒟 m Pt k (blockCorner m 𝒟.L (coarseTurn m E.1 E.2.2))) :
    SeejTame Λ 10 fun θ : Fin r → ℝ => 𝒟.model.rowN m (4 * 𝒟.t') (moveCfg M 𝒟.T v θ V) E := by
  have h1 := C.adj (n := 3) (A := fun θ => 𝒟.model.nuOf m (𝒟.model.zeta m (4 * 𝒟.t') (moveCfg M 𝒟.T v θ V)))
    (B := fun θ => 𝒟.model.wOf m (𝒟.model.zeta m (4 * 𝒟.t') (moveCfg M 𝒟.T v θ V))) (E := E)
    (fun e he => C.nu (f := (E.1, e)) (k := k + 2) (by omega)
      (seej_kerMf' (i := e.1) (y := e.2) (j := E.2.1) (Y := E.2.2) C.sc h he))
    (fun Y hY => C.w (o := (E.1, Y)) (k := k + 1) (by omega) (seej_kerMc (i := E.2.1) (Z := E.2.2) C.sc h hY))
  have hz := C.zeta (by omega : k ≤ 23) h
  have h2 := SeejTame.sub C.two (hz.mono C.one (by norm_num : 2 ≤ 3 + 2)) h1
  exact (C.half (SeejTame.inner C.two hz h2)).mono C.one (by norm_num)

/-! ### The sum of the assigned rows -/

lemma card_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 24 * 𝒟.R) {c : ℝ} (hc : c ≤ 32) :
    c * (Pt.card * (2 * ρ + 6 * 𝒟.L + 1) ^ 2 : ℝ) ≤ Λ ^ 1 := by
  rw [pow_one]
  refine le_trans ?_ C.card
  have hL : (0 : ℝ) ≤ 𝒟.L := Nat.cast_nonneg _
  gcongr

omit C in
lemma near5 {B : Finset (TorusSite (m * 𝒟.L))} (h : ∃ s ∈ Pt, SeedWithin m 𝒟.L (5 * 𝒟.R) B s) :
    𝒟.near m Pt ((5 : ℕ) : ℝ) B := by rw [Nat.cast_ofNat]; exact h

theorem assigned (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) :
    SeejTame Λ 15 fun θ : Fin r → ℝ => 𝒟.model.assignedRows m 𝒟.d0 𝒟.t (4 * 𝒟.t') 𝒟.R (moveCfg M 𝒟.T v θ V) (q θ) tag Pt := by
  have hR : (0 : ℝ) ≤ 𝒟.R := Nat.cast_nonneg _
  have hρ0 : 0 ≤ 5 * (𝒟.R : ℝ) := by positivity
  have hρ : 5 * (𝒟.R : ℝ) ≤ 24 * 𝒟.R := by linarith
  have h1 := SeejTame.sum_ite (k := 1) C.one (fun f : FineRow m 𝒟.L => ∃ s ∈ Pt, SeedWithin m 𝒟.L (5 * 𝒟.R) {fineTurn m 𝒟.L f.1 f.2.2} s)
    ((card_fineRow_near_le (Cp := Pt) hρ0).trans (C.card_le hρ0 hρ le_rfl))
    (f := fun f θ => 𝒟.model.rowF m 𝒟.d0 𝒟.t (4 * 𝒟.t') (moveCfg M 𝒟.T v θ V) (q θ) f) fun f hf =>
      C.rowF (k := 5) (by norm_num) (near5 hf)
  have h2 := SeejTame.sum_ite (k := 1) C.one
    (fun o : ObsRow m => ∃ s ∈ Pt, SeedWithin m 𝒟.L (5 * 𝒟.R) (blockSites m 𝒟.L (coarseTurn m o.1 o.2)) s)
    ((card_obsRow_near_le (Cp := Pt) hρ0).trans (C.card_le hρ0 hρ (by norm_num)))
    (f := fun o θ => 𝒟.model.rowB m (4 * 𝒟.t') (moveCfg M 𝒟.T v θ V) (q θ) tag o) fun o ho =>
      C.rowB tag (k := 6) (by norm_num) (seej_block (k := 5) C.sc (near5 ho))
  have h3 := SeejTame.sum_ite (k := 1) C.one
    (fun E : CoarseRow m => ∃ s ∈ Pt, SeedWithin m 𝒟.L (5 * 𝒟.R) (blockSites m 𝒟.L (coarseTurn m E.1 E.2.2)) s)
    ((card_coarseRow_near_le (Cp := Pt) hρ0).trans (C.card_le hρ0 hρ le_rfl)) (n := 12)
    (f := fun E θ => 𝒟.model.rowC m 𝒟.d0 (4 * 𝒟.t') (moveCfg M 𝒟.T v θ V) E +
      𝒟.model.rowU m (4 * 𝒟.t') (moveCfg M 𝒟.T v θ V) (q θ) tag E + 𝒟.model.rowN m (4 * 𝒟.t') (moveCfg M 𝒟.T v θ V) E)
    fun E hE => by
      have hn : SeejNear 𝒟 m Pt 6 (blockCorner m 𝒟.L (coarseTurn m E.1 E.2.2)) :=
        seej_block (k := 5) C.sc (near5 hE)
      exact SeejTame.add C.two (SeejTame.add C.two (C.rowC (by norm_num) hn) (C.rowU tag (by norm_num) hn))
        ((C.rowN (by norm_num) hn).mono C.one (Nat.le_succ _))
  have h4 := SeejTame.add C.two ((SeejTame.add C.two h1 h2).mono C.one (by norm_num : 10 + 1 + 1 ≤ 12 + 1)) h3
  refine (h4.mono C.one (by norm_num : 12 + 1 + 1 ≤ 15)).congr (Filter.Eventually.of_forall fun θ => ?_)
  unfold StepModel.assignedRows
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun f _ => seej_if rfl)
    (Finset.sum_congr rfl fun o _ => seej_if rfl)) (Finset.sum_congr rfl fun E _ => seej_if rfl)

end SeejCtx

end PCMMassGap
