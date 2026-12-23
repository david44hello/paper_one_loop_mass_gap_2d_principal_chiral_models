-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Proofs.AdjointCasimir
public import PCMMassGap.Proofs.OrderedAnnulusScore

/-!
# Section 2.2 Ordered-Score Derivations, Five-Term Expansion, and `2π`-Scaled Annulus (§2.2)

Proves the concrete Section 2.2 analytical and algebraic identities directly in Lean:
1. **Second-order ordered-score duality (`eq:dual2`)** on any probability space `(Ω, P)` carrying
   a score-derivation pair `(Z, D)` satisfying `E[D_u F] = E[Z(u) F]` (`eq:score`) and the
   Leibniz product rule: for `s(f, g) = Z(f) Z(g) - D_f(Z(g))`,
   - `E[s(f, g)] = 0`,
   - `E[s(f, g) · F] = E[D_g (D_f F)]`.
2. **Exact five-term noncommutative pair identity (`eq:five`)**: without assuming `[D_f, D_g] = 0`,
   `E[s(f, g) · s(u, w)] = E[(D_f Z(u))(D_g Z(w)) + (D_g Z(u))(D_f Z(w))`
   `  + Z(w) D_g D_f Z(u) + Z(u) D_g D_f Z(w) - D_g D_f D_u Z(w)]`.
3. **Concrete `2π`-scaled 90°-symmetric frequency annulus `annulusInt M K`** (`v1.tex:241–252`):
   - `annulusInt_nonzero`, `annulusInt_rot90`,
   - `annulus2Pi_casimir`: exact `1 / (2π)²` radial scaling with `adjoint_casimir_general`,
     `∑_{k ∈ 𝒜} ∑_a |2π k|⁻² ‖[A k̂, T_a]‖_HS² = (M.cG / 2) (‖A₁‖² + ‖A₂‖²) T_2pi(𝒜)`.
4. **Two-contact-product bound (`v1.tex:742–765`)**: combining `contact_tensor_transpose_le`
   with the Parseval synthesis bound and `∑_i ‖V_i‖² = Λ + err`.
5. **Ring × Gaussian product-space verification of `eq:score`** (`E[D_u F] = E[Z(u) F]`) from
   ring IBP + Gaussian IBP + skew-symmetry `⟨n, A n⟩ = 0` (`v1.tex:387–410`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-! ### 1. Score-Derivation Algebra: `eq:dual2` & Exact Five-Term `eq:five` (§2.2) -/

/-- A probability space `(Ω, P)` equipped with a family of boundary-vanishing rotation directions
`Dir`, score random variables `Z : Dir → Ω → ℝ`, and derivation operators `D : Dir → (Ω → ℝ) → Ω → ℝ`
acting on a subalgebra `Smooth` of polynomial-growth observables satisfying `eq:score` and the
Leibniz product rule (`v1.tex:387–410`). -/
structure ScoreDerivAlgebra (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Dir : Type*) where
  Smooth : (Ω → ℝ) → Prop
  Z : Dir → Ω → ℝ
  D : Dir → (Ω → ℝ) → Ω → ℝ
  smooth_const : ∀ c : ℝ, Smooth (fun _ => c)
  smooth_Z : ∀ u : Dir, Smooth (Z u)
  smooth_add : ∀ {F G}, Smooth F → Smooth G → Smooth (fun ω => F ω + G ω)
  smooth_sub : ∀ {F G}, Smooth F → Smooth G → Smooth (fun ω => F ω - G ω)
  smooth_mul : ∀ {F G}, Smooth F → Smooth G → Smooth (fun ω => F ω * G ω)
  smooth_D : ∀ (u : Dir) {F}, Smooth F → Smooth (D u F)
  smooth_integrable : ∀ {F}, Smooth F → Integrable F P
  D_const : ∀ (u : Dir) (c : ℝ) (ω : Ω), D u (fun _ => c) ω = 0
  D_add : ∀ (u : Dir) {F G}, Smooth F → Smooth G → ∀ ω,
    D u (fun ω => F ω + G ω) ω = D u F ω + D u G ω
  D_sub : ∀ (u : Dir) {F G}, Smooth F → Smooth G → ∀ ω,
    D u (fun ω => F ω - G ω) ω = D u F ω - D u G ω
  D_mul : ∀ (u : Dir) {F G}, Smooth F → Smooth G → ∀ ω,
    D u (fun ω => F ω * G ω) ω = D u F ω * G ω + F ω * D u G ω
  /-- Integration by parts (`eq:score`): `E[D_u F] = E[Z(u) F]` for every smooth `F`. -/
  ibp : ∀ (u : Dir) {F}, Smooth F → ∫ ω, D u F ω ∂P = ∫ ω, Z u ω * F ω ∂P

/-- Ordered-score summand `s(f, g) = Z(f) Z(g) - D_f(Z(g))` (`v1.tex:541`). -/
def orderedScoreTerm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Dir : Type*}
    (A : ScoreDerivAlgebra Ω P Dir) (f g : Dir) (ω : Ω) : ℝ :=
  A.Z f ω * A.Z g ω - A.D f (A.Z g) ω

lemma orderedScoreTerm_smooth {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Dir : Type*}
    (A : ScoreDerivAlgebra Ω P Dir) (f g : Dir) :
    A.Smooth (orderedScoreTerm A f g) :=
  A.smooth_sub (A.smooth_mul (A.smooth_Z f) (A.smooth_Z g)) (A.smooth_D f (A.smooth_Z g))

/-- Exact second-order duality (`eq:dual2`, `v1.tex:546–556`):
`E[s(f, g) · F] = E[D_g (D_f F)]` for every smooth test `F`. -/
public theorem orderedScore_dual2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Dir : Type*}
    (A : ScoreDerivAlgebra Ω P Dir) (f g : Dir) {F : Ω → ℝ} (hF : A.Smooth F) :
    (∫ ω, orderedScoreTerm A f g ω * F ω ∂P) = ∫ ω, A.D g (A.D f F) ω ∂P := by
  have hZg : A.Smooth (A.Z g) := A.smooth_Z g
  have hZf : A.Smooth (A.Z f) := A.smooth_Z f
  have hZgF : A.Smooth (fun ω => A.Z g ω * F ω) := A.smooth_mul hZg hF
  have hDfg : A.Smooth (A.D f (A.Z g)) := A.smooth_D f hZg
  have hDfF : A.Smooth (A.D f F) := A.smooth_D f hF
  have h1 : (fun ω => orderedScoreTerm A f g ω * F ω) =
      fun ω => A.Z f ω * (A.Z g ω * F ω) - A.D f (A.Z g) ω * F ω := by
    ext ω; unfold orderedScoreTerm; ring
  have h2 : (fun ω => A.D f (fun ω' => A.Z g ω' * F ω') ω - A.D f (A.Z g) ω * F ω) =
      fun ω => A.Z g ω * A.D f F ω := by
    ext ω; rw [A.D_mul f hZg hF ω]; ring
  have hint1 : Integrable (fun ω => A.Z f ω * (A.Z g ω * F ω)) P :=
    A.smooth_integrable (A.smooth_mul hZf hZgF)
  have hint2 : Integrable (fun ω => A.D f (A.Z g) ω * F ω) P :=
    A.smooth_integrable (A.smooth_mul hDfg hF)
  have hint3 : Integrable (A.D f (fun ω => A.Z g ω * F ω)) P :=
    A.smooth_integrable (A.smooth_D f hZgF)
  rw [h1, integral_sub hint1 hint2, ← A.ibp f hZgF, ← integral_sub hint3 hint2, h2, ← A.ibp g hDfF]

/-- Every ordered-score summand `s(f, g)` has exact mean zero (`v1.tex:543`). -/
public theorem orderedScore_mean_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Dir : Type*}
    (A : ScoreDerivAlgebra Ω P Dir) (f g : Dir) :
    ∫ ω, orderedScoreTerm A f g ω ∂P = 0 := by
  have h := orderedScore_dual2 A f g (A.smooth_const 1)
  have hL : (fun ω => orderedScoreTerm A f g ω * (1 : ℝ)) = orderedScoreTerm A f g := by
    ext ω; ring
  have hR : A.D f (fun _ => (1 : ℝ)) = fun _ => 0 := by
    ext ω; exact A.D_const f 1 ω
  have hR2 : A.D g (A.D f (fun _ => (1 : ℝ))) = fun _ => 0 := by
    rw [hR]; ext ω; exact A.D_const g 0 ω
  rw [hL, hR2, integral_zero] at h
  exact h

/-- Exact five-term noncommutative expansion (`eq:five`, `v1.tex:593–596`):
for any two ordered-score summands `s(f, g)` and `s(u, w)`, without assuming `[D_f, D_g] = 0`,
`E[s(f, g) · s(u, w)] =`
`  E[(D_f Z(u))(D_g Z(w)) + (D_g Z(u))(D_f Z(w))`
`    + Z(w) D_g D_f Z(u) + Z(u) D_g D_f Z(w) - D_g D_f D_u Z(w)]`. -/
public theorem orderedScore_pair_five_terms {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Dir : Type*}
    (A : ScoreDerivAlgebra Ω P Dir) (f g u w : Dir) :
    (∫ ω, orderedScoreTerm A f g ω * orderedScoreTerm A u w ω ∂P) =
      ∫ ω, (A.D f (A.Z u) ω * A.D g (A.Z w) ω +
            A.D g (A.Z u) ω * A.D f (A.Z w) ω +
            A.Z w ω * A.D g (A.D f (A.Z u)) ω +
            A.Z u ω * A.D g (A.D f (A.Z w)) ω -
            A.D g (A.D f (A.D u (A.Z w))) ω) ∂P := by
  have hZu := A.smooth_Z u
  have hZw := A.smooth_Z w
  have hZuZw := A.smooth_mul hZu hZw
  have hDuZw := A.smooth_D u hZw
  have hsuw := orderedScoreTerm_smooth A u w
  rw [orderedScore_dual2 A f g hsuw]
  congr 1
  ext ω
  have hDf_suw : A.D f (orderedScoreTerm A u w) =
      fun ω' => (A.D f (A.Z u) ω' * A.Z w ω' + A.Z u ω' * A.D f (A.Z w) ω') -
        A.D f (A.D u (A.Z w)) ω' := by
    ext ω'
    change A.D f (fun x => A.Z u x * A.Z w x - A.D u (A.Z w) x) ω' = _
    rw [A.D_sub f hZuZw hDuZw ω', A.D_mul f hZu hZw ω']
  have h1 : A.Smooth (fun ω' => A.D f (A.Z u) ω' * A.Z w ω') :=
    A.smooth_mul (A.smooth_D f hZu) hZw
  have h2 : A.Smooth (fun ω' => A.Z u ω' * A.D f (A.Z w) ω') :=
    A.smooth_mul hZu (A.smooth_D f hZw)
  have h3 : A.Smooth (A.D f (A.D u (A.Z w))) := A.smooth_D f hDuZw
  rw [hDf_suw, A.D_sub g (A.smooth_add h1 h2) h3 ω, A.D_add g h1 h2 ω,
    A.D_mul g (A.smooth_D f hZu) hZw ω, A.D_mul g hZu (A.smooth_D f hZw) ω]
  ring

/-- Finite sum of ordered-score summands `S₀ = ∑_{i ∈ I} s(f_i, g_i)` has exact mean zero. -/
public theorem orderedScoreSum_mean_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Dir ι : Type*}
    (A : ScoreDerivAlgebra Ω P Dir) (I : Finset ι) (f g : ι → Dir) :
    ∫ ω, (∑ i ∈ I, orderedScoreTerm A (f i) (g i) ω) ∂P = 0 := by
  rw [integral_finsetSum I (fun i _ => A.smooth_integrable (orderedScoreTerm_smooth A (f i) (g i)))]
  exact Finset.sum_eq_zero fun i _ => orderedScore_mean_zero A (f i) (g i)

/-- Exact covariance identity for `S₀ = ∑_{i ∈ I} s(f_i, g_i)` against any smooth `F`:
`E[S₀ · F] = ∑_{i ∈ I} E[D_{g_i} (D_{f_i} F)]`. -/
public theorem orderedScoreSum_cov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Dir ι : Type*}
    (A : ScoreDerivAlgebra Ω P Dir) (I : Finset ι) (f g : ι → Dir)
    {F : Ω → ℝ} (hF : A.Smooth F) :
    (∫ ω, (∑ i ∈ I, orderedScoreTerm A (f i) (g i) ω) * F ω ∂P) =
      ∑ i ∈ I, ∫ ω, A.D (g i) (A.D (f i) F) ω ∂P := by
  have hrew : (fun ω => (∑ i ∈ I, orderedScoreTerm A (f i) (g i) ω) * F ω) =
      fun ω => ∑ i ∈ I, orderedScoreTerm A (f i) (g i) ω * F ω := by
    ext ω; rw [Finset.sum_mul]
  rw [hrew, integral_finsetSum I (fun i _ =>
    A.smooth_integrable (A.smooth_mul (orderedScoreTerm_smooth A (f i) (g i)) hF))]
  exact Finset.sum_congr rfl fun i _ => orderedScore_dual2 A (f i) (g i) hF

/-- Exact ordered second-moment reduction of `E[S₀²]` (`v1.tex:586–596`):
combining `ordered_pair_symmetry_sum` with `orderedScore_pair_five_terms`, `E[S₀²]` equals the
ordered sum (`p_i ≥ p_j`, weight `2` if `p_j < p_i`, weight `1` if `p_i = p_j`) of the exact
five-term noncommutative expectation `eq:five`. -/
public theorem orderedScoreSum_sq_ordered_five_terms {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Dir ι : Type*}
    (A : ScoreDerivAlgebra Ω P Dir) (I : Finset ι) (p : ι → ℝ) (f g : ι → Dir) :
    (∫ ω, (∑ i ∈ I, orderedScoreTerm A (f i) (g i) ω) ^ 2 ∂P) =
      ∑ i ∈ I, ∑ j ∈ I,
        (let term := ∫ ω, (A.D (f i) (A.Z (f j)) ω * A.D (g i) (A.Z (g j)) ω +
            A.D (g i) (A.Z (f j)) ω * A.D (f i) (A.Z (g j)) ω +
            A.Z (g j) ω * A.D (g i) (A.D (f i) (A.Z (f j))) ω +
            A.Z (f j) ω * A.D (g i) (A.D (f i) (A.Z (g j))) ω -
            A.D (g i) (A.D (f i) (A.D (f j) (A.Z (g j)))) ω) ∂P
         if p j < p i then 2 * term else if p i = p j then term else 0) := by
  have hsq : (fun ω => (∑ i ∈ I, orderedScoreTerm A (f i) (g i) ω) ^ 2) =
      fun ω => ∑ i ∈ I, ∑ j ∈ I, orderedScoreTerm A (f i) (g i) ω * orderedScoreTerm A (f j) (g j) ω := by
    ext ω; rw [sq, Finset.sum_mul_sum]
  rw [hsq]
  have hint_pair : ∀ i j,
      Integrable (fun ω => orderedScoreTerm A (f i) (g i) ω * orderedScoreTerm A (f j) (g j) ω) P :=
    fun i j => A.smooth_integrable
      (A.smooth_mul (orderedScoreTerm_smooth A (f i) (g i)) (orderedScoreTerm_smooth A (f j) (g j)))
  rw [integral_finsetSum I (fun i _ => integrable_finsetSum I (fun j _ => hint_pair i j))]
  have hinner : ∀ i ∈ I,
      (∫ ω, ∑ j ∈ I, orderedScoreTerm A (f i) (g i) ω * orderedScoreTerm A (f j) (g j) ω ∂P) =
      ∑ j ∈ I, ∫ ω, orderedScoreTerm A (f i) (g i) ω * orderedScoreTerm A (f j) (g j) ω ∂P :=
    fun i _ => integral_finsetSum I (fun j _ => hint_pair i j)
  rw [Finset.sum_congr rfl hinner]
  let M : ι → ι → ℝ := fun i j =>
    ∫ ω, orderedScoreTerm A (f i) (g i) ω * orderedScoreTerm A (f j) (g j) ω ∂P
  have hsymm : ∀ i j, M i j = M j i := fun i j => by
    dsimp only [M]; congr 1; ext ω; ring
  have hord := ordered_pair_symmetry_sum I p M hsymm
  rw [hord]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp only [M]
  rw [orderedScore_pair_five_terms A (f i) (g i) (f j) (g j)]

/-! ### 2. Concrete `2π`-Scaled 90°-Symmetric Annulus `𝒜_int(M, K)` (`v1.tex:241–252`) -/

/-- Squared Euclidean norm `|2π k|² = (2π)² (k₁² + k₂²)` of a reciprocal-lattice frequency
`2π k ∈ 2π ℤ²` (`v1.tex:244`). -/
noncomputable def freq2PiNormSq (k : ℤ × ℤ) : ℝ :=
  (2 * Real.pi) ^ 2 * freqNormSq k

/-- Concrete integer-index annulus representing `𝒜 = {2π k ∈ 2π ℤ² : M ≤ |2π k| ≤ K}`:
all `k ∈ ℤ² \ {0}` with `(M / (2π))² ≤ k₁² + k₂² ≤ (K / (2π))²` (`v1.tex:244`). -/
noncomputable def annulusInt (M K : ℝ) : Finset (ℤ × ℤ) :=
  let N : ℤ := Nat.ceil (K / (2 * Real.pi))
  let box := Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N
  box.filter fun k =>
    k ≠ 0 ∧ (M / (2 * Real.pi)) ^ 2 ≤ freqNormSq k ∧ freqNormSq k ≤ (K / (2 * Real.pi)) ^ 2

/-- Reciprocal-lattice annulus sum `T = ∑_{k ∈ 𝒜} |2π k|⁻²` (`v1.tex:246`). -/
noncomputable def annulus2PiT (M K : ℝ) : ℝ :=
  ∑ k ∈ annulusInt M K, (freq2PiNormSq k)⁻¹

public lemma annulusInt_nonzero {M K : ℝ} {k : ℤ × ℤ} (hk : k ∈ annulusInt M K) : k ≠ 0 := by
  unfold annulusInt at hk
  exact (Finset.mem_filter.mp hk).2.1

public lemma annulusInt_rot90 {M K : ℝ} {k : ℤ × ℤ} (hk : k ∈ annulusInt M K) :
    rot90 k ∈ annulusInt M K := by
  unfold annulusInt at hk ⊢
  rcases Finset.mem_filter.mp hk with ⟨hbox, hne, hlo, hhi⟩
  rcases Finset.mem_product.mp hbox with ⟨h1, h2⟩
  rcases Finset.mem_Icc.mp h1 with ⟨h1l, h1u⟩
  rcases Finset.mem_Icc.mp h2 with ⟨h2l, h2u⟩
  refine Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [rot90]
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Finset.mem_Icc.mpr ⟨h1l, h1u⟩⟩
  · intro hc
    apply hne
    unfold rot90 at hc
    have ha := congrArg Prod.fst hc
    have hb := congrArg Prod.snd hc
    simp only [Prod.fst_zero, Prod.snd_zero] at ha hb
    ext
    · change k.1 = 0; omega
    · change k.2 = 0; omega
  · have hr : freqNormSq (rot90 k) = freqNormSq k := by
      unfold freqNormSq rot90; push_cast; ring
    rwa [hr]
  · have hr : freqNormSq (rot90 k) = freqNormSq k := by
      unfold freqNormSq rot90; push_cast; ring
    rwa [hr]

/-- Uniform `2π`-scaled Section 2.2 angular Casimir sum with ONE fixed orthonormal Lie basis `T`
across ALL cutoffs `(M_cut, K_cut)`:
`∑_{k ∈ 𝒜} ∑_a |2π k|⁻² ‖[A k̂, T_a]‖_HS² = (M.cG / 2) (‖A₁‖² + ‖A₂‖²) T_2pi(M_cut, K_cut)`. -/
public theorem annulus2Pi_square_symmetry_casimir_uniform
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) :
    ∃ T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      (∀ a, (T a)ᴴ = -T a) ∧
      (∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0) ∧
      (∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
        Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
        X ∈ Submodule.span ℝ (Set.range T)) ∧
      (∀ (M_cut K_cut : ℝ) (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        A₁ ∈ Submodule.span ℝ (Set.range T) →
        A₂ ∈ Submodule.span ℝ (Set.range T) →
        (∑ k ∈ annulusInt M_cut K_cut, ∑ a : Fin M.dim,
          (freq2PiNormSq k)⁻¹ *
            frobNormSq
              (matAd
                ((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
                 (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂)
                (T a))) =
          (M.cG / 2) * (frobNormSq A₁ + frobNormSq A₂) * annulus2PiT M_cut K_cut) := by
  rcases adjoint_casimir_general M hM with ⟨T, hskew, horth, hspan, hcas⟩
  refine ⟨T, hskew, horth, hspan, fun M_cut K_cut A₁ A₂ hA₁ hA₂ => ?_⟩
  let 𝒜 := annulusInt M_cut K_cut
  have hrot_id := annulus_rot90_identities 𝒜
    (fun k hk => annulusInt_nonzero hk) (fun k hk => annulusInt_rot90 hk)
  have hfacL :
      (∑ k ∈ 𝒜, ∑ a : Fin M.dim,
        (freq2PiNormSq k)⁻¹ *
          frobNormSq
            (matAd
              ((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
               (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂)
              (T a))) =
      ((2 * Real.pi) ^ 2)⁻¹ *
        (∑ k ∈ 𝒜, ∑ a : Fin M.dim,
          (freqNormSq k)⁻¹ *
            frobNormSq
              (matAd
                ((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
                 (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂)
                (T a))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold freq2PiNormSq
    rw [mul_inv, mul_assoc]
  have hterm : ∀ k ∈ 𝒜,
      (∑ a : Fin M.dim,
        (freqNormSq k)⁻¹ *
          frobNormSq
            (matAd
              ((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
               (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂)
              (T a))) =
      M.cG * (
        ((k.1 : ℝ) ^ 2 / freqNormSq k ^ 2) * frobNormSq A₁ +
        2 * (((k.1 : ℝ) * (k.2 : ℝ)) / freqNormSq k ^ 2) * frobInner A₁ A₂ +
        ((k.2 : ℝ) ^ 2 / freqNormSq k ^ 2) * frobNormSq A₂) := by
    intro k hk
    have hne : k ≠ 0 := annulusInt_nonzero hk
    have hpos : 0 < freqNormSq k := by
      unfold freqNormSq
      by_contra hle
      push Not at hle
      have hk1 : (k.1 : ℝ) = 0 := by nlinarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]
      have hk2 : (k.2 : ℝ) = 0 := by nlinarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]
      exact hne (Prod.ext (by exact_mod_cast hk1) (by exact_mod_cast hk2))
    rw [← Finset.mul_sum]
    have hmem : ((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
        (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂) ∈ Submodule.span ℝ (Set.range T) := by
      refine Submodule.add_mem _ ?_ ?_
      · exact Submodule.smul_mem _ ((k.1 : ℝ) / Real.sqrt (freqNormSq k)) hA₁
      · exact Submodule.smul_mem _ ((k.2 : ℝ) / Real.sqrt (freqNormSq k)) hA₂
    rw [hcas _ hmem]
    have hskew_g : ∀ X ∈ Submodule.span ℝ (Set.range T), Xᴴ = -X := by
      intro X hX
      refine Submodule.span_induction (p := fun Y _ => Yᴴ = -Y) ?_ ?_ ?_ ?_ hX
      · rintro _ ⟨a, rfl⟩; exact hskew a
      · simp
      · intro x y _ _ hx hy; rw [Matrix.conjTranspose_add, hx, hy]; abel
      · intro r x _ hx
        change ((r : ℂ) • x)ᴴ = -((r : ℂ) • x)
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hx, smul_neg]
    have hsym : (A₂ᴴ * A₁).trace.re = (A₁ᴴ * A₂).trace.re := by
      have h1 : (A₁ᴴ * A₂).trace = star (A₂ᴴ * A₁).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [h1, Complex.star_def, Complex.conj_re]
    have hnorm_lin :
        frobNormSq ((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
          (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂) =
        ((k.1 : ℝ) / Real.sqrt (freqNormSq k)) ^ 2 * frobNormSq A₁ +
        2 * (((k.1 : ℝ) / Real.sqrt (freqNormSq k)) * ((k.2 : ℝ) / Real.sqrt (freqNormSq k))) *
          frobInner A₁ A₂ +
        ((k.2 : ℝ) / Real.sqrt (freqNormSq k)) ^ 2 * frobNormSq A₂ := by
      set α := (k.1 : ℝ) / Real.sqrt (freqNormSq k)
      set β := (k.2 : ℝ) / Real.sqrt (freqNormSq k)
      unfold frobNormSq frobInner
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]
      rw [hsym]
      ring
    rw [hnorm_lin]
    have hsq : (Real.sqrt (freqNormSq k)) ^ 2 = freqNormSq k := Real.sq_sqrt hpos.le
    have h1 : (freqNormSq k)⁻¹ * ((k.1 : ℝ) / Real.sqrt (freqNormSq k)) ^ 2 =
        (k.1 : ℝ) ^ 2 / freqNormSq k ^ 2 := by
      rw [div_pow, hsq]; field_simp [hpos.ne']
    have h2 : (freqNormSq k)⁻¹ * ((k.2 : ℝ) / Real.sqrt (freqNormSq k)) ^ 2 =
        (k.2 : ℝ) ^ 2 / freqNormSq k ^ 2 := by
      rw [div_pow, hsq]; field_simp [hpos.ne']
    have h3 : (freqNormSq k)⁻¹ *
        (((k.1 : ℝ) / Real.sqrt (freqNormSq k)) * ((k.2 : ℝ) / Real.sqrt (freqNormSq k))) =
        ((k.1 : ℝ) * (k.2 : ℝ)) / freqNormSq k ^ 2 := by
      have hmul : Real.sqrt (freqNormSq k) * Real.sqrt (freqNormSq k) = freqNormSq k :=
        Real.mul_self_sqrt hpos.le
      rw [div_mul_div_comm, hmul]; field_simp [hpos.ne']
    calc (freqNormSq k)⁻¹ * (M.cG * (((k.1 : ℝ) / Real.sqrt (freqNormSq k)) ^ 2 * frobNormSq A₁ +
          2 * (((k.1 : ℝ) / Real.sqrt (freqNormSq k)) * ((k.2 : ℝ) / Real.sqrt (freqNormSq k))) *
            frobInner A₁ A₂ +
          ((k.2 : ℝ) / Real.sqrt (freqNormSq k)) ^ 2 * frobNormSq A₂))
        = M.cG * (((freqNormSq k)⁻¹ * ((k.1 : ℝ) / Real.sqrt (freqNormSq k)) ^ 2) * frobNormSq A₁ +
          2 * ((freqNormSq k)⁻¹ * (((k.1 : ℝ) / Real.sqrt (freqNormSq k)) *
            ((k.2 : ℝ) / Real.sqrt (freqNormSq k)))) * frobInner A₁ A₂ +
          ((freqNormSq k)⁻¹ * ((k.2 : ℝ) / Real.sqrt (freqNormSq k)) ^ 2) * frobNormSq A₂) := by ring
      _ = M.cG * (((k.1 : ℝ) ^ 2 / freqNormSq k ^ 2) * frobNormSq A₁ +
          2 * (((k.1 : ℝ) * (k.2 : ℝ)) / freqNormSq k ^ 2) * frobInner A₁ A₂ +
          ((k.2 : ℝ) ^ 2 / freqNormSq k ^ 2) * frobNormSq A₂) := by rw [h1, h2, h3]
  have hsum_inner :
      (∑ k ∈ 𝒜, ∑ a : Fin M.dim,
        (freqNormSq k)⁻¹ *
          frobNormSq
            (matAd
              ((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
               (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂)
              (T a))) =
      (M.cG / 2) * (frobNormSq A₁ + frobNormSq A₂) * ∑ k ∈ 𝒜, (freqNormSq k)⁻¹ := by
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hrot_id.1, hrot_id.2.1, hrot_id.2.2]
    ring
  have hfacR : annulus2PiT M_cut K_cut =
      ((2 * Real.pi) ^ 2)⁻¹ * ∑ k ∈ 𝒜, (freqNormSq k)⁻¹ := by
    unfold annulus2PiT freq2PiNormSq 𝒜
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [mul_inv]
  rw [hfacL, hsum_inner, hfacR]
  ring

/-- Exact `2π`-scaled Section 2.2 angular Casimir sum on `annulusInt M_cut K_cut`:
`∑_{k ∈ 𝒜} ∑_a |2π k|⁻² ‖[A k̂, T_a]‖_HS² = (M.cG / 2) (‖A₁‖² + ‖A₂‖²) T_2pi(M_cut, K_cut)`. -/
public theorem annulus2Pi_square_symmetry_casimir
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) (M_cut K_cut : ℝ) :
    ∃ T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      (∀ a, (T a)ᴴ = -T a) ∧
      (∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0) ∧
      (∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
        Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
        X ∈ Submodule.span ℝ (Set.range T)) ∧
      (∀ A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
        A₁ ∈ Submodule.span ℝ (Set.range T) →
        A₂ ∈ Submodule.span ℝ (Set.range T) →
        (∑ k ∈ annulusInt M_cut K_cut, ∑ a : Fin M.dim,
          (freq2PiNormSq k)⁻¹ *
            frobNormSq
              (matAd
                ((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
                 (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂)
                (T a))) =
          (M.cG / 2) * (frobNormSq A₁ + frobNormSq A₂) * annulus2PiT M_cut K_cut) := by
  rcases annulus_square_symmetry_casimir M hM (annulusInt M_cut K_cut)
    (fun k hk => annulusInt_nonzero hk) (fun k hk => annulusInt_rot90 hk) with
    ⟨T, hskew, horth, hspan, hcas⟩
  refine ⟨T, hskew, horth, hspan, fun A₁ A₂ hA₁ hA₂ => ?_⟩
  have hfacL :
      (∑ k ∈ annulusInt M_cut K_cut, ∑ a : Fin M.dim,
        (freq2PiNormSq k)⁻¹ *
          frobNormSq
            (matAd
              ((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
               (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂)
              (T a))) =
      ((2 * Real.pi) ^ 2)⁻¹ *
        (∑ k ∈ annulusInt M_cut K_cut, ∑ a : Fin M.dim,
          (freqNormSq k)⁻¹ *
            frobNormSq
              (matAd
                ((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
                 (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂)
                (T a))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold freq2PiNormSq
    rw [mul_inv, mul_assoc]
  have hfacR : annulus2PiT M_cut K_cut =
      ((2 * Real.pi) ^ 2)⁻¹ * ∑ k ∈ annulusInt M_cut K_cut, (freqNormSq k)⁻¹ := by
    unfold annulus2PiT freq2PiNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [mul_inv]
  rw [hfacL, hcas A₁ A₂ hA₁ hA₂, hfacR]
  ring

/-! ### 3. Two-Contact-Product Bound (`v1.tex:742–765`) -/

/-- Exact Section 2.2 two-contact-product upper bound:
for any finite families `U, V : ι → Fin d → ℝ` (realified complex `L²` contact vectors)
satisfying the Parseval synthesis bound `‖∑_i z_i U_i‖² ≤ C_syn · ∑_i z_i²`,
the combined direct + transposed contact sum satisfies
`∑_{i,j} ⟨U_i, U_j⟩ ⟨V_i, V_j⟩ + ∑_{i,j} ⟨V_i, U_j⟩ ⟨U_i, V_j⟩ ≤ 2 C_syn ∑_i ‖V_i‖²`. -/
public theorem two_contact_products_le {ι : Type*} [Fintype ι] {d : ℕ}
    (U V : ι → Fin d → ℝ) (Csyn : ℝ)
    (hsyn : ∀ z : ι → ℝ,
      (∑ m : Fin d, (∑ i : ι, z i * U i m) ^ 2) ≤ Csyn * ∑ i : ι, (z i) ^ 2) :
    (∑ i : ι, ∑ j : ι,
      (∑ m : Fin d, U i m * U j m) * (∑ n : Fin d, V i n * V j n)) +
    (∑ i : ι, ∑ j : ι,
      (∑ m : Fin d, V i m * U j m) * (∑ n : Fin d, U i n * V j n)) ≤
      2 * Csyn * ∑ i : ι, ∑ n : Fin d, (V i n) ^ 2 := by
  have htrans := contact_tensor_transpose_le U V
  have hsq : (∑ i : ι, ∑ j : ι,
      (∑ m : Fin d, U i m * U j m) * (∑ n : Fin d, V i n * V j n)) =
      ∑ n : Fin d, ∑ m : Fin d, (∑ i : ι, V i n * U i m) ^ 2 := by
    have h1 : ∀ n : Fin d,
        (∑ m : Fin d, (∑ i : ι, V i n * U i m) ^ 2) =
        ∑ i : ι, ∑ j : ι, (∑ m : Fin d, U i m * U j m) * (V i n * V j n) := by
      intro n
      have hexp : ∀ m : Fin d,
          (∑ i : ι, V i n * U i m) ^ 2 =
          ∑ i : ι, ∑ j : ι, (U i m * U j m) * (V i n * V j n) := by
        intro m
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul]
    symm
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
  have hbound : (∑ n : Fin d, ∑ m : Fin d, (∑ i : ι, V i n * U i m) ^ 2) ≤
      Csyn * ∑ i : ι, ∑ n : Fin d, (V i n) ^ 2 := by
    calc (∑ n : Fin d, ∑ m : Fin d, (∑ i : ι, V i n * U i m) ^ 2)
        ≤ ∑ n : Fin d, Csyn * ∑ i : ι, (V i n) ^ 2 :=
          Finset.sum_le_sum fun n _ => hsyn (fun i => V i n)
      _ = Csyn * ∑ n : Fin d, ∑ i : ι, (V i n) ^ 2 := by rw [← Finset.mul_sum]
      _ = Csyn * ∑ i : ι, ∑ n : Fin d, (V i n) ^ 2 := by
          have hcomm : (∑ n : Fin d, ∑ i : ι, (V i n) ^ 2) = ∑ i : ι, ∑ n : Fin d, (V i n) ^ 2 :=
            Finset.sum_comm
          rw [hcomm]
  linarith

/-! ### 4. Product-Space Verification of `eq:score` (`v1.tex:387–410`) -/

/-- Exact verification of `eq:score` (`E[D_u F] = E[Z(u) F]`) on a product probability space
`Ω_ring × Ω_gauss` when `D_u = ∂_u^{ring} + D_u^{rot} + D_u^{trans}`, where:
- ring rotation obeys `[Liu, Lemma 4.4]` IBP `E_{ring}[∂_u F] = E_{ring}[j(d_S u) F]`,
- Gaussian rotation is skew-symmetric (`E_{gauss}[D_u^{rot} F] = 0` since `n · [u, n] = 0` and
  `div([u, n]) = 0`),
- Gaussian translation by `v_u(ω)` (independent of `n`) obeys Gaussian IBP
  `E_{gauss}[D_u^{trans} F] = E_{gauss}[⟨v_u(ω), n⟩ F]`. -/
public theorem product_space_score_ibp
    {Ω_ring Ω_gauss : Type*} [MeasurableSpace Ω_ring] [MeasurableSpace Ω_gauss]
    (P_ring : Measure Ω_ring) (P_gauss : Measure Ω_gauss)
    [IsProbabilityMeasure P_ring] [IsProbabilityMeasure P_gauss]
    (j_score : Ω_ring → ℝ) (noise_score : Ω_ring → Ω_gauss → ℝ)
    (F dRingF DrotF DtransF : Ω_ring × Ω_gauss → ℝ)
    (hint_ring : Integrable dRingF (P_ring.prod P_gauss))
    (hint_rot : Integrable DrotF (P_ring.prod P_gauss))
    (hint_trans : Integrable DtransF (P_ring.prod P_gauss))
    (hint_jF : Integrable (fun p : Ω_ring × Ω_gauss => j_score p.1 * F p) (P_ring.prod P_gauss))
    (hint_nF : Integrable (fun p : Ω_ring × Ω_gauss => noise_score p.1 p.2 * F p)
      (P_ring.prod P_gauss))
    (h_ring_ibp : ∀ n : Ω_gauss,
      (∫ ω, dRingF (ω, n) ∂P_ring) = ∫ ω, j_score ω * F (ω, n) ∂P_ring)
    (h_rot_zero : ∀ ω : Ω_ring, (∫ n, DrotF (ω, n) ∂P_gauss) = 0)
    (h_trans_ibp : ∀ ω : Ω_ring,
      (∫ n, DtransF (ω, n) ∂P_gauss) = ∫ n, noise_score ω n * F (ω, n) ∂P_gauss) :
    (∫ p, (dRingF p + DrotF p + DtransF p) ∂(P_ring.prod P_gauss)) =
      ∫ p, (j_score p.1 + noise_score p.1 p.2) * F p ∂(P_ring.prod P_gauss) := by
  have hint12 : Integrable (fun p => dRingF p + DrotF p) (P_ring.prod P_gauss) :=
    hint_ring.add hint_rot
  have hL1 : (∫ p, (dRingF p + DrotF p + DtransF p) ∂(P_ring.prod P_gauss)) =
      (∫ p, dRingF p ∂(P_ring.prod P_gauss)) +
      (∫ p, DrotF p ∂(P_ring.prod P_gauss)) +
      (∫ p, DtransF p ∂(P_ring.prod P_gauss)) := by
    rw [integral_add hint12 hint_trans, integral_add hint_ring hint_rot]
  have hR1 : (∫ p, (j_score p.1 + noise_score p.1 p.2) * F p ∂(P_ring.prod P_gauss)) =
      (∫ p, j_score p.1 * F p ∂(P_ring.prod P_gauss)) +
      (∫ p, noise_score p.1 p.2 * F p ∂(P_ring.prod P_gauss)) := by
    have hrew : (fun p : Ω_ring × Ω_gauss => (j_score p.1 + noise_score p.1 p.2) * F p) =
        fun p => j_score p.1 * F p + noise_score p.1 p.2 * F p := by ext p; ring
    rw [hrew, integral_add hint_jF hint_nF]
  have h1 : (∫ p, dRingF p ∂(P_ring.prod P_gauss)) =
      ∫ p, j_score p.1 * F p ∂(P_ring.prod P_gauss) := by
    rw [integral_prod_symm _ hint_ring, integral_prod_symm _ hint_jF]
    exact integral_congr_ae (Filter.Eventually.of_forall h_ring_ibp)
  have h2 : (∫ p, DrotF p ∂(P_ring.prod P_gauss)) = 0 := by
    rw [integral_prod _ hint_rot]
    simp_rw [h_rot_zero]
    exact integral_zero _ _
  have h3 : (∫ p, DtransF p ∂(P_ring.prod P_gauss)) =
      ∫ p, noise_score p.1 p.2 * F p ∂(P_ring.prod P_gauss) := by
    rw [integral_prod _ hint_trans, integral_prod _ hint_nF]
    exact integral_congr_ae (Filter.Eventually.of_forall h_trans_ibp)
  rw [hL1, hR1, h1, h2, h3, add_zero]

end PCMMassGap
