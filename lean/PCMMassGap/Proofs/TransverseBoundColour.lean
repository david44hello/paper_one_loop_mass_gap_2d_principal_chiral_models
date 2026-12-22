-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.TransverseBoundExtract

/-!
# All colours, and the form of the external statement

* `exists_comm_coeff`: in a simple nonabelian model every basis element is a combination of
  commutators of basis elements. This takes the place of the finite spanning family of `v1.tex:362`.
* `total_bound`: the weighted sum of second moments for every unit colour and each direction.
* `integral_field_eq`: the second moment of the joint current equals the ring expectation in the
  statement of the transverse current bound.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-- Every basis element is a combination of commutators of basis elements. -/
theorem exists_comm_coeff (M : PCMGroupRep) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (hsimple : ∀ I : Submodule ℝ (Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      I ≤ Submodule.span ℝ (Set.range T) →
      (∀ Y ∈ Submodule.span ℝ (Set.range T), ∀ Z ∈ I, matAd Y Z ∈ I) →
      I = ⊥ ∨ I = Submodule.span ℝ (Set.range T))
    (hcas : ∀ b, ∑ a : Fin M.dim, frobNormSq (matAd (T a) (T b)) = M.cG) :
    ∃ d : Fin M.dim → Fin M.dim × Fin M.dim → ℝ, ∀ c,
      T c = ∑ p : Fin M.dim × Fin M.dim, ((d c p : ℝ) : ℂ) • matAd (T p.1) (T p.2) := by
  set v : Fin M.dim × Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun p => matAd (T p.1) (T p.2) with hv
  set g := Submodule.span ℝ (Set.range T) with hg
  set I := Submodule.span ℝ (Set.range v) with hI
  have hIg : I ≤ g := Submodule.span_le.mpr (by rintro _ ⟨p, rfl⟩; exact hclosed p.1 p.2)
  -- commutators of elements of the algebra lie in `I`
  have hcomm : ∀ Y ∈ g, ∀ Z ∈ g, matAd Y Z ∈ I := by
    have hadd1 : ∀ Y Y' Z : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
        matAd (Y + Y') Z = matAd Y Z + matAd Y' Z := fun Y Y' Z => by unfold matAd; noncomm_ring
    have hadd2 : ∀ Y Z Z' : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
        matAd Y (Z + Z') = matAd Y Z + matAd Y Z' := fun Y Z Z' => by unfold matAd; noncomm_ring
    have hsm1 : ∀ (r : ℝ) (Y Z : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        matAd (r • Y) Z = r • matAd Y Z := fun r Y Z => by
      unfold matAd; rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    have hsm2 : ∀ (r : ℝ) (Y Z : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        matAd Y (r • Z) = r • matAd Y Z := fun r Y Z => by
      unfold matAd; rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    have h0l : ∀ Z : Matrix (Fin M.repDim) (Fin M.repDim) ℂ, matAd 0 Z = 0 := fun Z => by
      unfold matAd; simp
    have h0r : ∀ Y : Matrix (Fin M.repDim) (Fin M.repDim) ℂ, matAd Y 0 = 0 := fun Y => by
      unfold matAd; simp
    intro Y hY Z hZ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hY
    · rintro _ ⟨a, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hZ
      · rintro _ ⟨b, rfl⟩; exact Submodule.subset_span ⟨(a, b), rfl⟩
      · rw [h0r]; exact I.zero_mem
      · intro Z Z' _ _ h1 h2; rw [hadd2]; exact I.add_mem h1 h2
      · intro r Z _ h1; rw [hsm2]; exact I.smul_mem r h1
    · rw [h0l]; exact I.zero_mem
    · intro Y Y' _ _ h1 h2; rw [hadd1]; exact I.add_mem h1 h2
    · intro r Y _ h1; rw [hsm1]; exact I.smul_mem r h1
  have hne : I ≠ ⊥ := by
    intro h0
    have hz : ∀ p, v p = 0 := fun p => by
      have : v p ∈ I := Submodule.subset_span ⟨p, rfl⟩
      rw [h0] at this; exact (Submodule.mem_bot ℝ).mp this
    have h1 := hcas ⟨0, M.dim_pos⟩
    have h2 : ∑ a : Fin M.dim, frobNormSq (matAd (T a) (T ⟨0, M.dim_pos⟩)) = 0 :=
      Finset.sum_eq_zero fun a _ => by
        have := hz (a, ⟨0, M.dim_pos⟩)
        simp only [hv] at this
        rw [this]; simp [frobNormSq, frobInner]
    have h3 := M.cG_pos
    rw [h2] at h1; linarith
  have hall : I = g := (hsimple I hIg fun Y hY Z hZ => hcomm Y hY Z (hIg hZ)).resolve_left hne
  have hmem : ∀ c, ∃ d : Fin M.dim × Fin M.dim → ℝ, ∑ p, d p • v p = T c := fun c => by
    have : T c ∈ I := by rw [hall]; exact Submodule.subset_span ⟨c, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).mp this
  choose d hd using hmem
  exact ⟨d, fun c => (hd c).symm⟩

namespace TBCell

variable {M : PCMGroupRep} (X : TBCell M)

lemma pw_comb_le {ι : Type*} (s : Finset ι) (d : ι → ℝ)
    (Y : ι → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (g : Fin 2 → ℝ → ℝ → ℝ) (n : ℤ × ℤ) :
    X.pw (∑ i ∈ s, ((d i : ℝ) : ℂ) • Y i) g n ≤ (∑ i ∈ s, d i ^ 2) * ∑ i ∈ s, X.pw (Y i) g n := by
  unfold pw
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun σ _ => X.integral_J_comb_sq_le s d Y _

/-- The gradient of a potential is bounded everywhere. -/
lemma abs_cd_ang_le {m : ℕ} {Mc : ℝ} (hm : 9 * (m : ℝ) ≤ Mc) {r ρ : ℝ} (hr : 0 ≤ r) (n : ℤ × ℤ)
    (hρ : r * (norm2Pi n + Mc) ≤ ρ) (σ : Bool) (μ : Fin 2) (x y : ℝ) :
    |tbCd X.S (ang m r n σ) μ x y| ≤ 4 * ρ := by
  have h2 : ang m r n σ = fun x y =>
      ∑ j ∈ tbIdx m, (r * tbCoef m j) * tbMode σ (n + tbShift m j) x y := by
    funext x y; exact ang_expand m r n σ x y
  have hn0 := norm2Pi_nonneg n
  have hMc : 0 ≤ Mc := le_trans (by positivity) hm
  rw [h2, tbCd_sum]
  have h3 : ∀ j ∈ tbIdx m, |r * tbCoef m j * tbCd X.S (tbMode σ (n + tbShift m j)) μ x y| ≤
      |r * tbCoef m j| * (norm2Pi n + Mc) := by
    intro j hj
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [tbCd_mode X.S_ne, abs_mul, abs_mul, abs_tbSgn, mul_one]
    have a1 := abs_cd_mult_le X.S_real_pos (n + tbShift m j) μ
    have a2 : norm2Pi (n + tbShift m j) ≤ norm2Pi n + Mc :=
      (norm2Pi_add_le' _ _).trans (by have := norm2Pi_tbShift_le m hj; linarith)
    calc _ ≤ (norm2Pi n + Mc) * 1 :=
          mul_le_mul (a1.trans a2) (abs_tbMode_le_one _ _ _ _) (abs_nonneg _) (by linarith)
      _ = _ := mul_one _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h3).trans ?_)
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (sum_abs_scaled m hr) (by linarith)).trans ?_
  linarith

/-- The weighted sum of second moments, for every unit colour and each spatial direction. -/
theorem total_bound (hM : IsSimpleNonAbelianModel M) (hLiu : LiuMomentBound)
    (T₀ : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (d : Fin M.dim → Fin M.dim × Fin M.dim → ℝ)
    (hd : ∀ c, T₀ c = ∑ p : Fin M.dim × Fin M.dim, ((d c p : ℝ) : ℂ) • matAd (T₀ p.1) (T₀ p.2)) :
    ∃ Ct Cz : ℝ, 0 < Ct ∧ 0 < Cz ∧ ∀ (X : TBCell M), X.T = T₀ →
      ∀ {m q : ℕ} {Mc H K κ : ℝ} (_ : X.Par m Mc H K κ) (_ : 1 ≤ q) (_ : 2 * (q : ℝ) ≤ X.S)
      (_ : Mc ≤ 2 * Real.pi * (q : ℝ)) (_ : 2 * Real.pi * (q : ℝ) ≤ 13 * Mc) (_ : 14 * Mc ≤ κ * X.L)
      {K₁ : ℝ} (_ : 1 ≤ K₁) (_ : K₁ ≤ K) (_ : K₁ + 13 * Mc ≤ H)
      (_ : Cz * (X.Q ^ 9 * (X.h + 1) * κ) ≤ 1)
      (_ : 72 * K ^ 2 * Real.exp (-(K / H)) *
        (640 * (X.h + 1) * X.Q ^ 2 * (X.S : ℝ) ^ 2 * 80 ^ 2) ≤ 1)
      (_ : 163840 * X.Q ^ 2 * Mc ^ 4 / (X.S : ℝ) ^ 2 ≤ 1)
      (μ : Fin 2) {A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (_ : A ∈ X.lie) (_ : nrm A = 1),
        ∑ n ∈ intFreqDisk2Pi K₁, (Mc + norm2Pi n)⁻¹ ^ 2 *
          X.pw A (inDir μ fun x z => tbPsi m x z ^ 2) n ≤ Ct * (X.h + 1) ^ 2 := by
  obtain ⟨Ca, Cz, hCa, hCz, hax⟩ := axis_bound hM hLiu
  set D : ℝ := ∑ c, ∑ p, d c p ^ 2 with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  set dm : ℝ := (M.dim : ℝ) with hdm
  have hdm1 : 1 ≤ dm := by rw [hdm]; exact_mod_cast M.dim_pos
  refine ⟨D * (18816 * dm * Ca + dm ^ 2) + 1, Cz, by positivity, hCz, ?_⟩
  intro X hXT m q Mc H K κ P hq hqS hq1 hq13 hκL K₁ hK₁ hK₁K hK₁H hz1 hz2 hz3 μ A hA hA1
  have hMc := P.hM
  have hh := X.hh
  have hQ := X.Q_pos
  have hS := X.S_real_pos
  have hpi := Real.pi_pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set tg : Fin 2 → ℝ → ℝ → ℝ := inDir μ fun x z => tbPsi m x z ^ 2 with htg
  -- the potentials
  have hncar : norm2Pi (carr q μ) = 2 * Real.pi * q := norm2Pi_carr q μ
  have hamp0 : 0 ≤ amp q μ := inv_nonneg.mpr (norm2Pi_nonneg _)
  have hρ : amp q μ * (norm2Pi (carr q μ) + Mc) ≤ 2 := by
    unfold amp
    rw [hncar, inv_mul_le_iff₀ (by positivity)]; linarith
  have hband : norm2Pi (carr q μ) + Mc ≤ κ * X.L := by rw [hncar]; linarith
  have hcell : ∀ σ, X.CellBd (tbCd X.S (ang m (amp q μ) (carr q μ) σ)) (fun _ => (32 : ℝ))
      (fun _ => κ * 32) := fun σ =>
    (X.cd_ang_cell P hamp0 hband hρ σ).mono (fun _ => by norm_num) (fun _ => by norm_num)
  have hglob : ∀ σ ν x y, |tbCd X.S (ang m (amp q μ) (carr q μ) σ) ν x y| ≤ 32 := fun σ ν x y =>
    (X.abs_cd_ang_le P.hm hamp0 _ hρ σ ν x y).trans (by norm_num)
  -- one axis
  have haxis : ∀ (b : Fin M.dim) (σ : Bool), ∑ α : Fin M.dim, ∑ i : Idx K,
      ∫ p, X.J (matAd (X.T α) (X.T b))
        (fun ν x z => X.grd m q μ σ ν x z * phi m Mc H K i x z) p ^ 2 ∂X.mu ≤ Ca * (X.h + 1) ^ 2 :=
    fun b σ => hax X P b (X.vanish_ang m _ _ σ) (by norm_num) (by norm_num) (hcell σ) (hglob σ) hz1 hz2
  -- one commutator colour
  let W : Matrix (Fin M.repDim) (Fin M.repDim) ℂ → ℝ := fun B =>
    ∑ n ∈ intFreqDisk2Pi K₁, (Mc + norm2Pi n)⁻¹ ^ 2 * X.pw B tg n
  have hW0 : ∀ B, 0 ≤ W B := fun B => Finset.sum_nonneg fun n _ =>
    mul_nonneg (sq_nonneg _) (X.pw_nonneg _ _ _)
  have hWp : ∀ p : Fin M.dim × Fin M.dim, W (matAd (X.T p.1) (X.T p.2)) ≤
      9408 * ∑ σ : Bool, ∑ i : Idx K, ∫ ω, X.J (matAd (X.T p.1) (X.T p.2))
          (fun ν x z => X.grd m q μ σ ν x z * phi m Mc H K i x z) ω ^ 2 ∂X.mu + (X.h + 1) ^ 2 := by
    intro p
    refine (X.extract_sum_le P hq hqS hq13 hK₁ hK₁K hK₁H μ (X.ad_mem (X.T_mem p.1) (X.T_mem p.2))).trans ?_
    refine add_le_add le_rfl ?_
    have hn : nrm (matAd (X.T p.1) (X.T p.2)) ^ 2 ≤ 4 := by
      have h1 := nrm_ad_le (X.T p.1) (X.T p.2)
      rw [X.nrm_T, X.nrm_T] at h1
      have := pow_le_pow_left₀ (nrm_nonneg _) h1 2; linarith
    have h2 : 40960 * (X.h + 1) ^ 2 * X.Q ^ 2 * nrm (matAd (X.T p.1) (X.T p.2)) ^ 2 * Mc ^ 4 / (X.S : ℝ) ^ 2 =
        (X.h + 1) ^ 2 * (nrm (matAd (X.T p.1) (X.T p.2)) ^ 2 * (40960 * X.Q ^ 2 * Mc ^ 4 / (X.S : ℝ) ^ 2)) := by
      ring
    rw [h2]
    refine mul_le_of_le_one_right (sq_nonneg _) ?_
    refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans (le_trans (le_of_eq (by ring)) hz3)
  have hcard : ∀ r : ℝ, ∑ _α : Fin M.dim, r = dm * r := fun r => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hWS : ∑ p : Fin M.dim × Fin M.dim, W (matAd (X.T p.1) (X.T p.2)) ≤
      (18816 * dm * Ca + dm ^ 2) * (X.h + 1) ^ 2 := by
    refine (Finset.sum_le_sum fun p _ => hWp p).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    have h1 : ∀ σ : Bool, ∑ p : Fin M.dim × Fin M.dim, ∑ i : Idx K,
        ∫ ω, X.J (matAd (X.T p.1) (X.T p.2))
          (fun ν x z => X.grd m q μ σ ν x z * phi m Mc H K i x z) ω ^ 2 ∂X.mu ≤
        dm * (Ca * (X.h + 1) ^ 2) := by
      intro σ
      rw [Fintype.sum_prod_type_right, ← hcard]
      exact Finset.sum_le_sum fun b _ => haxis b σ
    have h2 : ∑ _p : Fin M.dim × Fin M.dim, (X.h + 1) ^ 2 = dm ^ 2 * (X.h + 1) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    rw [h2, Fintype.sum_bool]
    have := h1 true; have := h1 false
    linarith
  -- the basis colours
  have hWT : ∀ c, W (X.T c) ≤ (∑ p, d c p ^ 2) * ∑ p : Fin M.dim × Fin M.dim, W (matAd (X.T p.1) (X.T p.2)) := by
    intro c
    have hc : X.T c = ∑ p : Fin M.dim × Fin M.dim, ((d c p : ℝ) : ℂ) • matAd (X.T p.1) (X.T p.2) := by
      rw [hXT]; exact hd c
    dsimp only [W]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    have h1 := X.pw_comb_le Finset.univ (d c) (fun p : Fin M.dim × Fin M.dim =>
      matAd (X.T p.1) (X.T p.2)) tg n
    rw [← hc] at h1
    refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans (le_of_eq ?_)
    rw [← Finset.mul_sum]; ring
  -- a general unit colour
  have hWA : W A ≤ ∑ c, W (X.T c) := by
    have hexp := X.expand hA
    have hsq : ∑ c, frobInner (X.T c) A ^ 2 = 1 := by
      rw [frobNormSq_eq_sum_frobInner_sq M X.T X.hskew X.horth A hA, ← nrm_sq, hA1, one_pow]
    dsimp only [W]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun n _ => ?_
    have h1 := X.pw_comb_le Finset.univ (fun c => frobInner (X.T c) A) X.T tg n
    rw [← hexp, hsq, one_mul] at h1
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  change W A ≤ _
  have hWS0 : 0 ≤ ∑ p : Fin M.dim × Fin M.dim, W (matAd (X.T p.1) (X.T p.2)) :=
    Finset.sum_nonneg fun p _ => hW0 _
  calc W A ≤ ∑ c, W (X.T c) := hWA
    _ ≤ ∑ c, (∑ p, d c p ^ 2) * ∑ p : Fin M.dim × Fin M.dim, W (matAd (X.T p.1) (X.T p.2)) :=
        Finset.sum_le_sum fun c _ => hWT c
    _ = D * ∑ p : Fin M.dim × Fin M.dim, W (matAd (X.T p.1) (X.T p.2)) := by rw [← Finset.sum_mul]
    _ ≤ D * ((18816 * dm * Ca + dm ^ 2) * (X.h + 1) ^ 2) := mul_le_mul_of_nonneg_left hWS hD0
    _ ≤ _ := by nlinarith [sq_nonneg (X.h + 1)]

/-! ### The form of the external statement -/

/-- The Hessian is homogeneous of degree two on combinations of the basis. -/
lemma hessian_scale {β : ℝ} {R : ℕ} (C₀ : PinnedCellData M β R)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (s : ℝ) (w : Fin 2 × Fin M.dim → ℝ) :
    pinnedCellHessian M C₀ (linCombPair T (fun i => s * w i)).1 (linCombPair T (fun i => s * w i)).2 =
      s ^ 2 * pinnedCellHessian M C₀ (linCombPair T w).1 (linCombPair T w).2 := by
  have h1 := cellHessianMat_quad_eq M C₀ T ((fun i => s * w i) ∘ finProdFinEquiv.symm)
  have h2 := cellHessianMat_quad_eq M C₀ T (w ∘ finProdFinEquiv.symm)
  have e : ∀ u : Fin 2 × Fin M.dim → ℝ, (u ∘ finProdFinEquiv.symm) ∘ finProdFinEquiv = u := fun u => by
    funext i; simp
  rw [e] at h1 h2
  rw [← h1, ← h2]
  have e2 : ((fun i => s * w i) ∘ finProdFinEquiv.symm) = s • (w ∘ finProdFinEquiv.symm) := rfl
  rw [e2, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring

/-- The second moment of the joint current of one mode, in the form of the external statement. -/
theorem integral_field_eq (m : ℕ) (n : ℤ × ℤ) (σ : Bool) (μ : Fin 2)
    {A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hA : A ∈ X.lie) (hA1 : nrm A = 1) (ph : ℝ → ℝ)
    (hph : ph = if σ then Real.sin else Real.cos) :
    ∫ p, X.J A (fun ν x z => inDir μ (fun x z => tbPsi m x z ^ 2) ν x z * tbMode σ n x z) p ^ 2 ∂X.mu =
      ringExpect M X.C (fun ω =>
        (ringFieldCurrent M X.C (modeMidField (X.R * X.L) m n ph A μ).1
          (modeMidField (X.R * X.L) m n ph A μ).2 ω) ^ 2 +
        ((X.L : ℝ) ^ 2)⁻¹ * ∑ c : Fin X.L × Fin X.L, (modeAnchorVal X.L m n ph c) ^ 2 *
          ((X.h + 1) - pinnedCellHessian M (restrictSubcell X.C ω c)
            (if μ = 0 then (A, (0 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)) else (0, A)).1
            (if μ = 0 then (A, (0 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)) else (0, A)).2)) := by
  set g : Fin 2 → ℝ → ℝ → ℝ := fun ν x z => inDir μ (fun x z => tbPsi m x z ^ 2) ν x z * tbMode σ n x z
    with hg
  have hmode : ∀ x z, tbMode σ n x z = ph (2 * Real.pi * ((n.1 : ℝ) * x + (n.2 : ℝ) * z)) := by
    intro x z; rw [hph]; unfold tbMode tbArg; cases σ <;> simp
  have hSS : ((X.R * X.L : ℕ) : ℝ) = (X.S : ℝ) := rfl
  have hE1 : X.edge₁ A (g 0) = (modeMidField (X.R * X.L) m n ph A μ).1 := by
    funext p
    unfold edge₁ modeMidField
    dsimp only
    rw [hSS]
    by_cases h : μ = 0
    · subst h
      simp only [hg, inDir, ite_true, hmode]; rfl
    · have h' : (0 : Fin 2) ≠ μ := Ne.symm h
      simp [hg, inDir, h, h']
  have hE2 : X.edge₂ A (g 1) = (modeMidField (X.R * X.L) m n ph A μ).2 := by
    funext p
    unfold edge₂ modeMidField
    dsimp only
    rw [hSS]
    by_cases h : μ = 1
    · subst h
      simp only [hg, inDir, ite_true, hmode]; rfl
    · have h' : (1 : Fin 2) ≠ μ := Ne.symm h
      simp [hg, inDir, h, h']
  have hsq := integral_jointCurrentOfField_sq_eq M X.hM X.hβ X.hh X.hR X.hL X.C X.T X.hskew X.horth
    X.hexp X.hsup (X.edge₁ A (g 0)) (X.edge₂ A (g 1)) (X.anc A g)
  change ∫ p, jointCurrentOfField M X.C X.h X.T (X.edge₁ A (g 0)) (X.edge₂ A (g 1)) (X.anc A g) p ^ 2
    ∂(jointCellMeasure M X.C) = _
  rw [hsq, hE1, hE2]
  congr 1
  funext ω
  congr 2
  refine Finset.sum_congr rfl fun c _ => ?_
  set u : ℝ := modeAnchorVal X.L m n ph c with hu
  let w : Fin 2 × Fin M.dim → ℝ := fun i => (if i.1 = μ then 1 else 0) * frobInner (X.T i.2) A
  have hanc : X.anc A g c = fun i => u * w i := by
    funext i
    unfold anc
    simp only [hg, inDir, w, hmode, hu, modeAnchorVal, cutoffChiReal_eq_tbPsi_sq]
    split_ifs <;> ring
  have hw : linCombPair X.T w =
      if μ = 0 then (A, (0 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)) else (0, A) := by
    have h1 := X.linComb_anc hA (fun ν _ _ => if ν = μ then (1 : ℝ) else 0) c
    have h2 : X.anc A (fun ν _ _ => if ν = μ then (1 : ℝ) else 0) c = w := rfl
    rw [h2] at h1
    rw [h1]
    fin_cases μ <;> simp
  have hsum : ∑ i : Fin 2 × Fin M.dim, (u * w i) ^ 2 = u ^ 2 := by
    have h1 : ∑ b, frobInner (X.T b) A ^ 2 = 1 := by
      rw [frobNormSq_eq_sum_frobInner_sq M X.T X.hskew X.horth A hA, ← nrm_sq, hA1, one_pow]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single μ]
    · simp only [w, ite_true, one_mul, mul_pow]
      rw [← Finset.mul_sum, h1, mul_one]
    · intro ν _ hν; simp [w, hν]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hanc, hessian_scale, hsum, hw]; ring

end TBCell

end PCMMassGap
