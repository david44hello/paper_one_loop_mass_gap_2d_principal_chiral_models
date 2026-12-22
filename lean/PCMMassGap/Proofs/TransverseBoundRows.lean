-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.TransverseBoundConst

/-!
# Summed remainder bounds for a family of directions

`Fam` collects what the argument needs from the directions `u_i = √(w(k_i)) ψ φ_i` of `v1.tex:310`:
the synthesis bounds for gradients and for endpoint averages, individual size bounds, the number of
directions and the sums of their sizes and of the squares. For such a family the remainders of the derivative formula are
square summable over the directions, with a small factor `κ` (band divided by `L`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-- If all linear combinations of `x` are bounded by `K |y|`, then `∑ x² ≤ K²`. -/
lemma sum_sq_le_of_linear {ι : Type*} [Fintype ι] (x : ι → ℝ) {K : ℝ}
    (h : ∀ y : ι → ℝ, |∑ i, y i * x i| ≤ K * Real.sqrt (∑ i, y i ^ 2)) :
    ∑ i, x i ^ 2 ≤ K ^ 2 := by
  have h0 : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 := h x
  have h2 : ∑ i, x i * x i = ∑ i, x i ^ 2 := Finset.sum_congr rfl fun _ _ => (sq _).symm
  rw [h2, abs_of_nonneg h0] at h1
  set s := Real.sqrt (∑ i, x i ^ 2) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = ∑ i, x i ^ 2 := Real.sq_sqrt h0
  rw [← hs2] at h1 ⊢
  rcases eq_or_lt_of_le hs0 with h3 | h3
  · rw [← h3]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; exact sq_nonneg K
  · have h4 : s ≤ K := by
      by_contra hc
      push Not at hc
      nlinarith
    exact pow_le_pow_left₀ hs0 h4 2

lemma tbCd_sum {ι : Type*} (s : Finset ι) (S : ℕ) (y : ι → ℝ) (φ : ι → ℝ → ℝ → ℝ) (μ : Fin 2)
    (x z : ℝ) : tbCd S (fun x z => ∑ i ∈ s, y i * φ i x z) μ x z =
      ∑ i ∈ s, y i * tbCd S (φ i) μ x z := by
  unfold tbCd
  split_ifs <;>
  · rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

lemma tbAv_sum {ι : Type*} (s : Finset ι) (S : ℕ) (y : ι → ℝ) (φ : ι → ℝ → ℝ → ℝ) (μ : Fin 2)
    (x z : ℝ) : tbAv S (fun x z => ∑ i ∈ s, y i * φ i x z) μ x z =
      ∑ i ∈ s, y i * tbAv S (φ i) μ x z := by
  unfold tbAv
  split_ifs <;>
  · rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring

namespace TBCell

variable {M : PCMGroupRep} (X : TBCell M)

/-- The Euclidean norm of a coefficient vector. -/
noncomputable def en {ι : Type*} [Fintype ι] (y : ι → ℝ) : ℝ := Real.sqrt (∑ i, y i ^ 2)

lemma en_nonneg {ι : Type*} [Fintype ι] (y : ι → ℝ) : 0 ≤ en y := Real.sqrt_nonneg _

lemma en_sq {ι : Type*} [Fintype ι] (y : ι → ℝ) : en y ^ 2 = ∑ i, y i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- A family of rotation angles with the bounds used in the transverse estimate. The number `κ` is
the band of the family divided by `L`, and `s i` is the size of the angle `φ i`. -/
structure Fam {ι : Type*} [Fintype ι] (φ : ι → ℝ → ℝ → ℝ) (s : ι → ℝ) (κ Cs : ℝ) : Prop where
  κ0 : 0 ≤ κ
  κ1 : κ ≤ 1
  Cs1 : 1 ≤ Cs
  van : ∀ i, X.Vanish (φ i)
  s0 : ∀ i, 0 ≤ s i
  synth : ∀ y : ι → ℝ, ∃ N O : Fin X.L × Fin X.L → ℝ,
    X.CellBd (tbCd X.S (fun x z => ∑ i, y i * φ i x z)) N O ∧
      ∑ c, N c ^ 2 ≤ (Cs * X.L * en y) ^ 2 ∧ ∑ c, O c ^ 2 ≤ (κ * Cs * X.L * en y) ^ 2
  avg : ∀ y : ι → ℝ, ∃ N O : Fin X.L × Fin X.L → ℝ,
    X.CellBd (fun μ x z => tbAv X.S (fun x z => ∑ i, y i * φ i x z) μ x z - ∑ i, y i * φ i x z) N O ∧
      ∑ c, N c ^ 2 ≤ (κ * Cs * en y) ^ 2 ∧ ∑ c, O c ^ 2 ≤ (κ * Cs * en y) ^ 2
  single : ∀ i, X.CellBd (tbCd X.S (φ i)) (fun _ => Cs) (fun _ => Cs)
  val : ∀ i, X.CellBd (fun _ => φ i) (fun _ => Cs * s i) (fun _ => κ * (Cs * s i))
  card : (Fintype.card ι : ℝ) ≤ Cs * (κ * X.L) ^ 2
  sum_s : ∑ i, s i ≤ Cs * (κ * X.L)
  sum_sq : ∑ i, s i ^ 2 ≤ Cs * (X.h + 1)

lemma vanish_sum {ι : Type*} [Fintype ι] {φ : ι → ℝ → ℝ → ℝ} (h : ∀ i, X.Vanish (φ i)) (y : ι → ℝ) :
    X.Vanish (fun x z => ∑ i, y i * φ i x z) := fun x hx =>
  Finset.sum_eq_zero fun i _ => by rw [h i x hx, mul_zero]

/-- The sum over the cells is at most `L` times the square sum root. -/
lemma cell_sum_le {N : Fin X.L × Fin X.L → ℝ} {K : ℝ} (hK : 0 ≤ K) (h : ∑ c, N c ^ 2 ≤ K ^ 2) :
    ∑ c, N c ≤ X.L * K := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin X.L × Fin X.L => (1 : ℝ)) N
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_mul] at h1
  have h2 : (∑ c, N c) ^ 2 ≤ (X.L * K) ^ 2 := by
    refine h1.trans ?_
    rw [mul_pow, sq (X.L : ℝ)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  exact (abs_le_of_sq_le_sq' h2 (mul_nonneg X.L_pos.le hK)).2

lemma cell_mul_le {N O : Fin X.L × Fin X.L → ℝ} {K K' : ℝ} (hK : 0 ≤ K) (hK' : 0 ≤ K')
    (h : ∑ c, N c ^ 2 ≤ K ^ 2) (h' : ∑ c, O c ^ 2 ≤ K' ^ 2) : ∑ c, N c * O c ≤ K * K' := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ N O
  have h2 : (∑ c, N c * O c) ^ 2 ≤ (K * K') ^ 2 := by
    rw [mul_pow]
    exact h1.trans (mul_le_mul h h' (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  exact (abs_le_of_sq_le_sq' h2 (mul_nonneg hK hK')).2

/-! ### Linearity of the ring part of the remainder -/

lemma Rdet_sum_left {ι : Type*} [Fintype ι] {a : Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (ha : a ∈ X.lie) {φ : ι → ℝ → ℝ → ℝ} (hφ : ∀ i, X.Vanish (φ i)) (y : ι → ℝ)
    (B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (f : Fin 2 → ℝ → ℝ → ℝ) (ω : X.Ring) :
    ∑ i, y i * X.Rdet ha (hφ i) B f ω = X.Rdet ha (X.vanish_sum hφ y) B f ω := by
  unfold Rdet
  have h := jointDerivRDet_linear_sum M X.C X.T y (fun i => (X.dir ha (hφ i)).u)
    (fun i => X.anc a (tbCd X.S (φ i))) (X.anc B f) (X.edge₁ B (f 0)) (X.edge₂ B (f 1)) ω
  dsimp only at h
  rw [h]
  have h1 : (fun x => ∑ i, ((y i : ℝ) : ℂ) • (X.dir ha (hφ i)).u x) =
      (X.dir ha (X.vanish_sum hφ y)).u := by
    funext x
    dsimp only [dir]
    simp only [smul_smul]
    rw [← Finset.sum_smul]
    congr 1; push_cast; rfl
  have h2 : (fun c j => ∑ i, y i * X.anc a (tbCd X.S (φ i)) c j) =
      X.anc a (tbCd X.S (fun x z => ∑ i, y i * φ i x z)) := by
    funext c j
    unfold anc
    rw [tbCd_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2]

private lemma fieldHessian_symm {β : ℝ} {R : ℕ} (C₀ : PinnedCellData M β R)
    (F₁ F₂ G₁ G₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    pinnedCellFieldHessianBilin M C₀ F₁ F₂ G₁ G₂ = pinnedCellFieldHessianBilin M C₀ G₁ G₂ F₁ F₂ := by
  unfold pinnedCellFieldHessianBilin
  have h1 : pinnedCellFieldContactBilin M C₀ F₁ F₂ G₁ G₂ =
      pinnedCellFieldContactBilin M C₀ G₁ G₂ F₁ F₂ := by
    funext ω
    unfold pinnedCellFieldContactBilin
    congr 1
    congr 1 <;> exact Finset.sum_congr rfl fun p _ => by rw [add_comm]
  rw [h1]
  congr 1
  congr 1
  funext ω
  ring

lemma Rdet_sum_right {ι : Type*} [Fintype ι] {a : Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (ha : a ∈ X.lie) {φ : ℝ → ℝ → ℝ} (hφ : X.Vanish φ) (y : ι → ℝ)
    (B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (f : ι → Fin 2 → ℝ → ℝ → ℝ) (ω : X.Ring) :
    ∑ i, y i * X.Rdet ha hφ B (f i) ω =
      X.Rdet ha hφ B (fun μ x z => ∑ i, y i * f i μ x z) ω := by
  unfold Rdet jointDerivRDet
  simp_rw [mul_left_comm (y _), ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · simp_rw [fieldHessian_symm (restrictSubcell X.C ω c) (fun q =>
      (discreteGradField (X.R * X.L) (X.dir ha hφ).u).1 (subcellShiftSite X.R c q))]
    rw [pinnedCellFieldHessianBilin_sum_left]
    congr 1
    · funext q
      unfold edge₁
      simp only [smul_smul]
      rw [← Finset.sum_smul]; congr 1; push_cast; rfl
    · funext q
      unfold edge₂
      simp only [smul_smul]
      rw [← Finset.sum_smul]; congr 1; push_cast; rfl
  · have h1 : (X.anc B (fun μ x z => ∑ i, y i * f i μ x z) c) ∘ finProdFinEquiv.symm =
        ∑ i, y i • ((X.anc B (f i) c) ∘ finProdFinEquiv.symm) := by
      funext k
      simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, anc]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, sum_dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_dotProduct, smul_eq_mul]

/-- The square mean of a linear function of the noise. -/
lemma integral_lin_sq {v : CellNoiseIdx M X.L → X.Ring → ℝ} (hv : ∀ i, RingSmooth M X.R X.L (v i)) :
    ∫ p : X.Om, (∑ i, v i p.1 * p.2 i) ^ 2 ∂X.mu = ∫ p : X.Om, ∑ i, v i p.1 ^ 2 ∂X.mu := by
  have hc : ∀ i k, RingSmooth M X.R X.L (fun ω => v i ω * v k ω) := fun i k =>
    ringSmooth_mul M _ _ (hv i) (hv k)
  have hs : ∀ i k, X.alg.Smooth (fun p => (v i p.1 * v k p.1) * (p.2 i * p.2 k)) := fun i k =>
    X.alg.smooth_mul (X.smooth_of_ring (hc i k)) (X.alg.smooth_mul (X.smooth_coord i) (X.smooth_coord k))
  have h1 : ∀ p : X.Om, (∑ i, v i p.1 * p.2 i) ^ 2 =
      ∑ i, ∑ k, (v i p.1 * v k p.1) * (p.2 i * p.2 k) := by
    intro p
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  simp_rw [h1]
  rw [X.alg.integral_sum' _ fun i _ => X.alg.smooth_sum _ fun k _ => hs i k]
  have h2 : ∀ p : X.Om, ∑ i, v i p.1 ^ 2 = ∑ i, v i p.1 * v i p.1 := fun p =>
    Finset.sum_congr rfl fun i _ => sq _
  simp_rw [h2]
  rw [X.alg.integral_sum' _ fun i _ => X.smooth_of_ring (hc i i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [X.alg.integral_sum' _ fun k _ => hs i k]
  have h3 := fun k => X.integral_ring_mul_coord (fun ω => v i ω * v k ω) i k
  simp_rw [h3]
  simp

/-- The square sum of `L⁻¹ E_c(u) F_c` over the noise indices. -/
lemma sum_WE_sq_le (d : ConcreteRotDir M X.R X.L) {B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (hB : B ∈ X.lie) {f : Fin 2 → ℝ → ℝ → ℝ} {N O : Fin X.L × Fin X.L → ℝ} (hf : X.CellBd f N O)
    (ω : X.Ring) {E V : ℝ}
    (hE : ∀ c, Real.sqrt (realFrobNormSq (X.Ec d ω c)) ≤ E) (hV : ∀ c, N c ≤ V) :
    ∑ i, X.WE d B f i ω ^ 2 ≤ 2 * (E * (nrm B * V)) ^ 2 := by
  have hL := X.L_pos
  rw [Fintype.sum_prod_type]
  have hcell : ∀ c : Fin X.L × Fin X.L, ∑ k : Fin 2 × Fin M.dim, X.WE d B f (c, k) ω ^ 2 ≤
      ((X.L : ℝ) ^ 2)⁻¹ * (2 * (E * (nrm B * V)) ^ 2) := by
    intro c
    have h1 : ∑ k : Fin 2 × Fin M.dim, X.WE d B f (c, k) ω ^ 2 =
        ((X.L : ℝ) ^ 2)⁻¹ * dotProduct
          ((X.Ec d ω c).mulVec ((X.anc B f c) ∘ finProdFinEquiv.symm))
          ((X.Ec d ω c).mulVec ((X.anc B f c) ∘ finProdFinEquiv.symm)) := by
      unfold WE
      rw [dotProduct, ← Equiv.sum_comp finProdFinEquiv, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [mul_pow, inv_pow, sq (Matrix.mulVec _ _ _)]
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (dotProduct_mulVec_sq_le_frob _ _).trans ?_
    have hN := hf.N0 c
    have hVc := hV c
    have hnB := nrm_nonneg B
    have h2 : dotProduct ((X.anc B f c) ∘ finProdFinEquiv.symm) ((X.anc B f c) ∘ finProdFinEquiv.symm) ≤
        2 * (nrm B * V) ^ 2 := by
      rw [X.dot_anc hB hB]
      have e0 := sq_le_sq.mpr ((hf.corner c 0).trans (hVc.trans (le_abs_self V)))
      have e1 := sq_le_sq.mpr ((hf.corner c 1).trans (hVc.trans (le_abs_self V)))
      rw [Fin.sum_univ_two, mul_pow, nrm_sq]
      have hB0 := frobNormSq_nonneg B
      change frobNormSq B * _ ≤ _
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add e0 e1) hB0]
    have h3 : realFrobNormSq (X.Ec d ω c) ≤ E ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hE c) 2
      rwa [Real.sq_sqrt (realFrobNormSq_nonneg _)] at this
    have h4 : 0 ≤ dotProduct ((X.anc B f c) ∘ finProdFinEquiv.symm)
        ((X.anc B f c) ∘ finProdFinEquiv.symm) :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    calc _ ≤ E ^ 2 * (2 * (nrm B * V) ^ 2) := mul_le_mul h3 h2 h4 (sq_nonneg _)
      _ = _ := by ring
  refine (Finset.sum_le_sum fun c _ => hcell c).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

omit X in
lemma nrm_ad_le (B a : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    nrm (matAd B a) ≤ 2 * (nrm B * nrm a) := by
  have h1 := frobNormSq_mul_le B a
  have h2 := frobNormSq_mul_le a B
  have ho : frobNormSq (matAd B a) ≤ 2 * (frobNormSq (B * a) + frobNormSq (a * B)) := by
    have hexp : ∀ P R : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
        frobNormSq (P - R) + frobNormSq (P + R) = 2 * (frobNormSq P + frobNormSq R) := by
      intro P R
      unfold frobNormSq frobInner
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.add_mul, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add, Complex.sub_re,
        Complex.add_re]
      ring
    have h3 := hexp (B * a) (a * B)
    have h4 := frobNormSq_nonneg (B * a + a * B)
    unfold matAd
    linarith
  have h5 : frobNormSq (matAd B a) ≤ (2 * (nrm B * nrm a)) ^ 2 := by
    rw [mul_pow, mul_pow, nrm_sq, nrm_sq]
    linarith
  unfold nrm at h5 ⊢
  exact Real.sqrt_le_iff.mpr ⟨by positivity, h5⟩

lemma noiseErr_smooth {a : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (ha : a ∈ X.lie)
    {φ : ℝ → ℝ → ℝ} (hφ : X.Vanish φ) (B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (f : Fin 2 → ℝ → ℝ → ℝ) : X.alg.Smooth (X.noiseErr ha hφ B f) := by
  have h : X.noiseErr ha hφ B f = fun p => ∑ k, X.WE (X.dir ha hφ) B f k p.1 * p.2 k :=
    funext (X.noiseErr_eq ha hφ B f)
  rw [h]
  exact X.alg.smooth_sum _ fun k _ =>
    X.alg.smooth_mul (X.smooth_of_ring (X.WE_smooth _ B f k)) (X.smooth_coord k)

lemma ringErr_smooth {a : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (ha : a ∈ X.lie)
    {φ : ℝ → ℝ → ℝ} (hφ : X.Vanish φ) {B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hB : B ∈ X.lie)
    (f : Fin 2 → ℝ → ℝ → ℝ) : X.alg.Smooth (fun p => X.ringErr ha hφ B f p.1) := by
  have h : (fun p : X.Om => X.ringErr ha hφ B f p.1) = fun p =>
      X.alg.D (X.dir ha hφ) (X.J B f) p -
        ((X.h + 1) * (frobInner a B * X.cornerMean (tbCd X.S φ) f) +
          X.J (matAd B a) (fun μ x y => f μ x y * φ x y) p + X.noiseErr ha hφ B f p) := by
    funext p; rw [X.D_J ha hφ hB f p]; ring
  rw [h]
  exact X.alg.smooth_sub (X.alg.smooth_D _ (X.J_smooth B f)) (X.alg.smooth_add
    (X.alg.smooth_add (X.alg.smooth_const _) (X.J_smooth _ _)) (X.noiseErr_smooth ha hφ B f))

lemma smooth_sq {F : X.Om → ℝ} (hF : X.alg.Smooth F) : X.alg.Smooth (fun p => F p ^ 2) := by
  simpa only [sq] using X.alg.smooth_mul hF hF

/-- A bound that holds for every configuration passes to the mean. -/
lemma integral_le_of_le {F : X.Om → ℝ} (hF : X.alg.Smooth F) {K : ℝ} (h : ∀ p, F p ≤ K) :
    ∫ p, F p ∂X.mu ≤ K := by
  refine (integral_mono (X.alg.smooth_integrable hF) (integrable_const K) h).trans ?_
  rw [integral_const, probReal_univ, one_smul]

/-- Linearity of the ring part of the remainder in the angle. -/
lemma ringErr_sum {ι : Type*} [Fintype ι] {a : Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (ha : a ∈ X.lie) {φ : ι → ℝ → ℝ → ℝ} (hφ : ∀ i, X.Vanish (φ i)) (y : ι → ℝ)
    (B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (f : Fin 2 → ℝ → ℝ → ℝ) (ω : X.Ring) :
    ∑ i, y i * X.ringErr ha (hφ i) B f ω =
      X.Rdet ha (X.vanish_sum hφ y) B f ω +
        X.j (matAd B a) (fun μ x z => f μ x z *
          (tbAv X.S (fun x z => ∑ i, y i * φ i x z) μ x z - ∑ i, y i * φ i x z)) ω := by
  have e1 : ∀ i, X.ringErr ha (hφ i) B f ω = X.Rdet ha (hφ i) B f ω +
      X.j (matAd B a) (fun μ x z => f μ x z * (tbAv X.S (φ i) μ x z - φ i x z)) ω := fun i => rfl
  simp_rw [e1, mul_add, Finset.sum_add_distrib]
  rw [X.Rdet_sum_left ha hφ y B f ω]
  congr 1
  rw [← X.j_sum Finset.univ (matAd B a) y
    (fun i μ x z => f μ x z * (tbAv X.S (φ i) μ x z - φ i x z)) ω]
  congr 1
  funext μ x z
  rw [tbAv_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The elementary sums over the cells in the duality argument. -/
private lemma cell_arith {κ V D : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hV : 0 ≤ V) (hD : 0 ≤ D)
    {N O N' O' : Fin X.L × Fin X.L → ℝ} (hO0 : ∀ c, 0 ≤ O c)
    (hN0' : ∀ c, 0 ≤ N' c)
    (sN : ∑ c, N c ≤ X.L * (X.L * D)) (sO : ∑ c, O c ≤ X.L * (X.L * (κ * D)))
    (sN' : ∑ c, N' c ≤ X.L * (κ * D)) (sO' : ∑ c, O' c ≤ X.L * (κ * D)) :
    ((X.L : ℝ) ^ 2)⁻¹ * ∑ c, (O c * (V + κ * V) + N c * (κ * V)) ≤ 3 * (κ * V * D) ∧
      (X.L : ℝ)⁻¹ * ∑ c, (V * N' c + (κ * V * N' c + V * O' c)) ≤ 3 * (κ * V * D) := by
  have hL := X.L_pos
  have hN0s : 0 ≤ ∑ c, N' c := Finset.sum_nonneg fun c _ => hN0' c
  have hO0s : 0 ≤ ∑ c, O c := Finset.sum_nonneg fun c _ => hO0 c
  constructor
  · rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, inv_mul_le_iff₀ (by positivity)]
    have e1 : V + κ * V ≤ 2 * V := by nlinarith
    have e2 := mul_le_mul sO e1 (by positivity) (by positivity)
    have e3 := mul_le_mul_of_nonneg_right sN (by positivity : 0 ≤ κ * V)
    calc _ ≤ _ := add_le_add e2 e3
      _ = _ := by ring
  · have e0 : ∑ c, (V * N' c + (κ * V * N' c + V * O' c)) =
        V * ∑ c, N' c + (κ * (V * ∑ c, N' c) + V * ∑ c, O' c) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [e0, inv_mul_le_iff₀ hL]
    have e2 := mul_le_mul_of_nonneg_left sN' hV
    have e3 := mul_le_mul_of_nonneg_left sO' hV
    have e4 : κ * (V * ∑ c, N' c) ≤ V * ∑ c, N' c :=
      mul_le_of_le_one_left (mul_nonneg hV hN0s) hκ1
    calc _ ≤ V * (X.L * (κ * D)) + (V * (X.L * (κ * D)) + V * (X.L * (κ * D))) :=
          add_le_add e2 (add_le_add (e4.trans e2) e3)
      _ = _ := by ring

/-- The ring parts of the remainder of one test field are square summable, for every ring. -/
theorem ring_row (hM : IsSimpleNonAbelianModel M) (hLiu : LiuMomentBound) :
    ∃ Cr : ℝ, 0 < Cr ∧ ∀ (X : TBCell M) {ι : Type} [Fintype ι] {φ : ι → ℝ → ℝ → ℝ} {s : ι → ℝ}
      {κ Cs : ℝ} (F : X.Fam φ s κ Cs) {a B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
      (ha : a ∈ X.lie) (_ : nrm a = 1) (_ : B ∈ X.lie) {f : Fin 2 → ℝ → ℝ → ℝ} {V : ℝ}, 0 ≤ V →
      X.CellBd f (fun _ => V) (fun _ => κ * V) → ∀ ω : X.Ring,
        ∑ i, X.ringErr ha (F.van i) B f ω ^ 2 ≤ (Cr * (Cs * X.Q ^ 3) * (κ * nrm B * V)) ^ 2 := by
  obtain ⟨C₁, hC₁, h1⟩ := abs_j_le hM hLiu
  obtain ⟨C₂, hC₂, h2⟩ := abs_Rdet_le hM hLiu
  refine ⟨3 * C₂ + 6 * C₁, by positivity, fun X ι _ φ s κ Cs F a B ha ha1 hB f V hV hf ω => ?_⟩
  have hκ0 := F.κ0
  have hCs : 0 < Cs := lt_of_lt_of_le one_pos F.Cs1
  have hQ := X.Q_pos
  have hnB := nrm_nonneg B
  have hAd : nrm (matAd B a) ≤ 2 * nrm B := by
    have := nrm_ad_le B a; rwa [ha1, mul_one] at this
  refine sum_sq_le_of_linear _ fun y => ?_
  obtain ⟨N, O, hNO, hN2, hO2⟩ := F.synth y
  obtain ⟨N', O', hNO', hN2', hO2'⟩ := F.avg y
  have hZ := en_nonneg y
  change _ ≤ _ * en y
  rw [X.ringErr_sum ha F.van y B f ω]
  have b1 := h2 X ha hB (X.vanish_sum F.van y) hNO hf ω
  have b2 := h1 X (X.ad_mem hB ha) (hf.mul hNO') ω
  rw [ha1, one_mul] at b1
  set D : ℝ := Cs * en y with hD
  have hD0 : 0 ≤ D := by positivity
  have sN := X.cell_sum_le (by positivity) hN2
  have sO := X.cell_sum_le (by positivity) hO2
  have sN' := X.cell_sum_le (by positivity) hN2'
  have sO' := X.cell_sum_le (by positivity) hO2'
  obtain ⟨t1, t2⟩ := X.cell_arith hκ0 F.κ1 hV hD0 hNO.O0 hNO'.N0
    (sN.trans (le_of_eq (by rw [hD]; ring))) (sO.trans (le_of_eq (by rw [hD]; ring)))
    (sN'.trans (le_of_eq (by rw [hD]; ring))) (sO'.trans (le_of_eq (by rw [hD]; ring)))
  have b1' := b1.trans (mul_le_mul_of_nonneg_left t1 (by positivity))
  have b2' := b2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hAd (by positivity)) t2
    (mul_nonneg (inv_nonneg.mpr X.L_pos.le) (Finset.sum_nonneg fun c _ => by
      have := hNO'.N0 c; have := hNO'.O0 c; positivity)) (by positivity))
  refine (abs_add_le _ _).trans ((add_le_add b1' b2').trans (le_of_eq ?_))
  rw [hD]; ring

/-- The noise parts of the remainder of one test field are square summable. -/
theorem noise_row (hM : IsSimpleNonAbelianModel M) (hLiu : LiuMomentBound) :
    ∃ Cr : ℝ, 0 < Cr ∧ ∀ (X : TBCell M) {ι : Type} [Fintype ι] {φ : ι → ℝ → ℝ → ℝ} {s : ι → ℝ}
      {κ Cs : ℝ} (F : X.Fam φ s κ Cs) {a B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
      (ha : a ∈ X.lie) (_ : nrm a = 1) (_ : B ∈ X.lie) {f : Fin 2 → ℝ → ℝ → ℝ} {V : ℝ}, 0 ≤ V →
      X.CellBd f (fun _ => V) (fun _ => κ * V) →
        ∑ i, ∫ p, X.noiseErr ha (F.van i) B f p ^ 2 ∂X.mu ≤
          Cr * (Cs ^ 3 * (X.Q ^ 6 * (κ * nrm B * V) ^ 2)) := by
  obtain ⟨C₃, hC₃, h3⟩ := Ec_frob_le hM hLiu
  refine ⟨8 * C₃ ^ 2, by positivity, fun X ι _ φ s κ Cs F a B ha ha1 hB f V hV hf => ?_⟩
  have hL := X.L_pos
  have hκ0 := F.κ0
  have hCs : 0 < Cs := lt_of_lt_of_le one_pos F.Cs1
  have hQ := X.Q_pos
  have hnB := nrm_nonneg B
  have hnoise : ∀ i, ∫ p, X.noiseErr ha (F.van i) B f p ^ 2 ∂X.mu ≤
      2 * (C₃ * X.Q ^ 3 * ((X.L : ℝ)⁻¹ * (2 * Cs)) * (nrm B * V)) ^ 2 := by
    intro i
    simp_rw [X.noiseErr_eq]
    rw [X.integral_lin_sq fun k => X.WE_smooth _ B f k]
    refine X.integral_le_of_le (X.alg.smooth_sum _ fun k _ =>
      X.smooth_sq (X.smooth_of_ring (X.WE_smooth _ B f k))) fun p => ?_
    refine X.sum_WE_sq_le _ hB hf p.1 (fun c => ?_) (fun _ => le_rfl)
    have := h3 X ha (F.van i) (F.single i) p.1 c
    rw [ha1, mul_one] at this
    exact this.trans (le_of_eq (by ring))
  refine (Finset.sum_le_sum fun i _ => hnoise i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right F.card (by positivity)).trans (le_of_eq ?_)
  field_simp
  ring

/-- The remainders of one test field are square summable over the family, with the factor `κ²`. -/
theorem row_bound (hM : IsSimpleNonAbelianModel M) (hLiu : LiuMomentBound) :
    ∃ Cr : ℝ, 0 < Cr ∧ ∀ (X : TBCell M) {ι : Type} [Fintype ι] {φ : ι → ℝ → ℝ → ℝ} {s : ι → ℝ}
      {κ Cs : ℝ} (F : X.Fam φ s κ Cs) {a B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
      (ha : a ∈ X.lie) (_ : nrm a = 1) (_ : B ∈ X.lie) {f : Fin 2 → ℝ → ℝ → ℝ} {V : ℝ}, 0 ≤ V →
      X.CellBd f (fun _ => V) (fun _ => κ * V) →
        ∑ i, ∫ p, (X.ringErr ha (F.van i) B f p.1 + X.noiseErr ha (F.van i) B f p) ^ 2 ∂X.mu ≤
          Cr * ((Cs * X.Q) ^ 6 * (κ * nrm B * V) ^ 2) := by
  obtain ⟨C₁, hC₁, h1⟩ := ring_row hM hLiu
  obtain ⟨C₂, hC₂, h2⟩ := noise_row hM hLiu
  refine ⟨2 * C₁ ^ 2 + 2 * C₂, by positivity, fun X ι _ φ s κ Cs F a B ha ha1 hB f V hV hf => ?_⟩
  have hsr := fun i => X.ringErr_smooth ha (F.van i) hB f
  have hsn := fun i => X.noiseErr_smooth ha (F.van i) B f
  have hterm : ∀ i, ∫ p, (X.ringErr ha (F.van i) B f p.1 + X.noiseErr ha (F.van i) B f p) ^ 2 ∂X.mu ≤
      2 * (∫ p : X.Om, X.ringErr ha (F.van i) B f p.1 ^ 2 ∂X.mu) +
        2 * ∫ p, X.noiseErr ha (F.van i) B f p ^ 2 ∂X.mu := by
    intro i
    have i1 := X.alg.smooth_integrable (X.smooth_sq (hsr i))
    have i2 := X.alg.smooth_integrable (X.smooth_sq (hsn i))
    have i3 := X.alg.smooth_integrable (X.smooth_sq (X.alg.smooth_add (hsr i) (hsn i)))
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul 2) (i2.const_mul 2)]
    refine integral_mono i3 ((i1.const_mul 2).add (i2.const_mul 2)) fun p => ?_
    change _ ≤ 2 * _ + 2 * _
    nlinarith [sq_nonneg (X.ringErr ha (F.van i) B f p.1 - X.noiseErr ha (F.van i) B f p)]
  refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hr : ∑ i, ∫ p : X.Om, X.ringErr ha (F.van i) B f p.1 ^ 2 ∂X.mu ≤
      (C₁ * (Cs * X.Q ^ 3) * (κ * nrm B * V)) ^ 2 := by
    rw [← X.alg.integral_sum' _ fun i _ => X.smooth_sq (hsr i)]
    exact X.integral_le_of_le (X.alg.smooth_sum _ fun i _ => X.smooth_sq (hsr i))
      fun p => h1 X F ha ha1 hB hV hf p.1
  have hn := h2 X F ha ha1 hB hV hf
  have hCs1 := F.Cs1
  have hCs : 0 < Cs := lt_of_lt_of_le one_pos hCs1
  have hQ := X.Q_pos
  have p2 : Cs ^ 2 ≤ Cs ^ 6 := pow_le_pow_right₀ hCs1 (by norm_num)
  have p3 : Cs ^ 3 ≤ Cs ^ 6 := pow_le_pow_right₀ hCs1 (by norm_num)
  set G : ℝ := X.Q ^ 6 * (κ * nrm B * V) ^ 2 with hG
  have hG0 : 0 ≤ G := by positivity
  have e1 : (C₁ * (Cs * X.Q ^ 3) * (κ * nrm B * V)) ^ 2 = C₁ ^ 2 * (Cs ^ 2 * G) := by rw [hG]; ring
  have e2 : (Cs * X.Q) ^ 6 * (κ * nrm B * V) ^ 2 = Cs ^ 6 * G := by rw [hG]; ring
  rw [e1] at hr
  rw [e2]
  have f1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right p2 hG0) (sq_nonneg C₁)
  have f2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right p3 hG0) hC₂.le
  linarith

end TBCell

end PCMMassGap
