-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# The tensor power theorem of Burnside, Brauer and Chevalley (§5.3)

Let `Q` be a compact group and `W` a nonzero finite-dimensional unitary representation of `Q` which
is faithful and has a conjugation `J` that commutes with `Q`. Then every nonzero unitary
representation `V` of `Q` has a nonzero intertwiner into some tensor power `W^{⊗ k}`, `k ≥ 1`.

The proof uses the theorem of Stone and Weierstrass.
- The products of matrix entries of `W` span a star subalgebra of `C(Q, ℂ)`. It separates points
  since `W` is faithful, hence it is dense.
- For `v' ∈ V` and `t ∈ W^{⊗ k}` the Haar average `v ↦ ∫ ⟨q v', v⟩ (q t) dq` is an intertwiner. If
  all of them vanish, then `q ↦ ⟨q v', v⟩` integrates to zero against each product of `k ≥ 1`
  entries.
- The constant function is a combination of products of two entries, since `‖q w‖² = ‖w‖²`.
- So `q ↦ ⟨q v', v⟩` integrates to zero against every continuous function, and `v' = 0`.

The last theorem is the statement for the effective group `(G × G) / diag Z(G)` of a model. There
`W ≠ 0` follows from faithfulness, since `G` has an element other than `1`.
-/

public section

namespace PCMMassGap.Proofs

open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory

section General

variable {Q : Type*} [Group Q] [TopologicalSpace Q]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-! ### Tensor powers of a representation -/

omit [Group Q] in
/-- A multilinear form on a finite-dimensional space is continuous along continuous vectors. -/
private lemma continuous_multilinear_comp {k : ℕ} (form : MultilinearMap ℂ (fun _ : Fin k => W) ℂ)
    (vec : Fin k → Q → W) (hvec : ∀ i, Continuous (vec i)) :
    Continuous (fun q => form (fun i => vec i q)) := by
  classical
  let basis := Module.finBasis ℂ W
  have hexpand : (fun q => form (fun i => vec i q)) = fun q =>
      ∑ idx : Fin k → Fin (Module.finrank ℂ W),
        (∏ i, basis.repr (vec i q) (idx i)) • form (fun i => basis (idx i)) := by
    funext q
    have hsum : (fun i => vec i q) = fun i => ∑ j, basis.repr (vec i q) j • basis j :=
      funext fun i => (basis.sum_repr _).symm
    conv_lhs => rw [hsum]
    rw [form.map_sum]
    exact Finset.sum_congr rfl fun idx _ => form.map_smul_univ _ _
  rw [hexpand]
  refine continuous_finsetSum _ fun idx _ => ?_
  have hcoord : ∀ i, Continuous (fun q => basis.repr (vec i q) (idx i)) := fun i =>
    ((basis.coord (idx i)).continuous_of_finiteDimensional).comp (hvec i)
  have hprod : Continuous (fun q => ∏ i, basis.repr (vec i q) (idx i)) :=
    continuous_finsetProd _ fun i _ => hcoord i
  exact hprod.smul continuous_const

/-- The `k`-th tensor power of a representation. -/
private noncomputable def tensorPowerRep (ρ : Q →* (W →ₗᵢ[ℂ] W)) (k : ℕ) :
    Q →* (PiTensorProduct ℂ (fun _ : Fin k => W) →ₗ[ℂ] PiTensorProduct ℂ (fun _ : Fin k => W)) where
  toFun q := PiTensorProduct.map (fun _ : Fin k => (ρ q).toLinearMap)
  map_one' := by
    rw [map_one]
    exact PiTensorProduct.map_one
  map_mul' p q := by
    rw [map_mul]
    exact PiTensorProduct.map_mul _ _

/-- The matrix entries of a tensor power are continuous. -/
private lemma continuous_tensorPowerRep_entry (ρ : Q →* (W →ₗᵢ[ℂ] W))
    (hρ : ∀ w : W, Continuous (fun q => ρ q w)) (k : ℕ)
    (form : PiTensorProduct ℂ (fun _ : Fin k => W) →ₗ[ℂ] ℂ)
    (tens : PiTensorProduct ℂ (fun _ : Fin k => W)) :
    Continuous (fun q => form (tensorPowerRep ρ k q tens)) := by
  induction tens using PiTensorProduct.induction_on with
  | smul_tprod scal vec =>
    have heq : (fun q => form (tensorPowerRep ρ k q (scal • PiTensorProduct.tprod ℂ vec))) =
        fun q => scal * (form.compMultilinearMap (PiTensorProduct.tprod ℂ))
          (fun i => ρ q (vec i)) := by
      funext q
      simp [tensorPowerRep, PiTensorProduct.map_tprod]
    rw [heq]
    exact continuous_const.mul
      (continuous_multilinear_comp _ (fun i q => ρ q (vec i)) fun i => hρ (vec i))
  | add x y hx hy =>
    simp only [map_add]
    exact hx.add hy

/-! ### Averaged intertwiners -/

variable [IsTopologicalGroup Q] [CompactSpace Q]

omit [IsTopologicalGroup Q] in
/-- A continuous function on the compact group is integrable. -/
private lemma integrable_of_continuous [MeasurableSpace Q] [BorelSpace Q] (μ : Measure Q)
    [μ.IsHaarMeasure] {func : Q → ℂ} (hfunc : Continuous func) : Integrable func μ :=
  hfunc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [IsTopologicalGroup Q] in
/-- The Haar average `v ↦ ∫ ⟨q v', v⟩ g(q) dq` as a linear form. -/
private lemma exists_averaged_form [MeasurableSpace Q] [BorelSpace Q] (μ : Measure Q)
    [μ.IsHaarMeasure] (π : Q →* (V →ₗᵢ[ℂ] V)) (hπ : ∀ v : V, Continuous (fun q => π q v))
    (v' : V) (func : Q → ℂ) (hfunc : Continuous func) :
    ∃ form : V →ₗ[ℂ] ℂ, ∀ v, form v = ∫ q, inner ℂ (π q v') v * func q ∂μ := by
  have hint : ∀ v, Integrable (fun q => inner ℂ (π q v') v * func q) μ := fun v =>
    integrable_of_continuous μ (((hπ v').inner continuous_const).mul hfunc)
  refine ⟨{ toFun := fun v => ∫ q, inner ℂ (π q v') v * func q ∂μ
            map_add' := fun x y => ?_
            map_smul' := fun scal x => ?_ }, fun v => rfl⟩
  · rw [← integral_add (hint x) (hint y)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun q => by
      simp only [inner_add_right, add_mul])
  · rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun q => by
      simp only [inner_smul_right, mul_assoc])

/-- The Haar average `v ↦ ∫ ⟨q v', v⟩ (q t) dq` is an intertwiner from `V` to `T`. -/
private lemma exists_averaged_intertwiner [MeasurableSpace Q] [BorelSpace Q] (μ : Measure Q)
    [μ.IsHaarMeasure] (π : Q →* (V →ₗᵢ[ℂ] V)) (hπ : ∀ v : V, Continuous (fun q => π q v))
    {T : Type*} [AddCommGroup T] [Module ℂ T] [Module.Finite ℂ T] (σ : Q →* (T →ₗ[ℂ] T))
    (hσ : ∀ (form : T →ₗ[ℂ] ℂ) (tens : T), Continuous (fun q => form (σ q tens)))
    (v' : V) (tens : T) :
    ∃ Ψ : V →ₗ[ℂ] T, (∀ r v, Ψ (π r v) = σ r (Ψ v)) ∧
      ∀ (form : T →ₗ[ℂ] ℂ) (v : V),
        form (Ψ v) = ∫ q, inner ℂ (π q v') v * form (σ q tens) ∂μ := by
  classical
  let basis := Module.finBasis ℂ T
  choose coef hcoef using fun j : Fin (Module.finrank ℂ T) =>
    exists_averaged_form μ π hπ v' (fun q => basis.coord j (σ q tens)) (hσ (basis.coord j) tens)
  let Ψ : V →ₗ[ℂ] T := ∑ j, (coef j).smulRight (basis j)
  have hform : ∀ (form : T →ₗ[ℂ] ℂ) (v : V),
      form (Ψ v) = ∫ q, inner ℂ (π q v') v * form (σ q tens) ∂μ := by
    intro form v
    have hexpand : ∀ q, inner ℂ (π q v') v * form (σ q tens) =
        ∑ j, inner ℂ (π q v') v * basis.coord j (σ q tens) * form (basis j) := by
      intro q
      conv_lhs => rw [← basis.sum_repr (σ q tens)]
      simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, Module.Basis.coord_apply,
        mul_assoc]
    have hint : ∀ j ∈ Finset.univ, Integrable
        (fun q => inner ℂ (π q v') v * basis.coord j (σ q tens) * form (basis j)) μ := fun j _ =>
      (integrable_of_continuous μ
        (((hπ v').inner continuous_const).mul (hσ (basis.coord j) tens))).mul_const _
    simp only [hexpand]
    rw [integral_finsetSum _ hint]
    simp only [Ψ, LinearMap.sum_apply, LinearMap.smulRight_apply, map_sum, map_smul, smul_eq_mul,
      hcoef, integral_mul_const]
  refine ⟨Ψ, fun r v => basis.ext_elem fun j => ?_, hform⟩
  have hleft := hform (basis.coord j) (π r v)
  have hright := hform ((basis.coord j).comp (σ r)) v
  rw [LinearMap.comp_apply] at hright
  rw [← Module.Basis.coord_apply, ← Module.Basis.coord_apply, hleft, hright,
    ← integral_mul_left_eq_self (fun q => inner ℂ (π q v') (π r v) * basis.coord j (σ q tens)) r]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  simp only [map_mul, LinearMap.comp_apply]
  change inner ℂ (π r (π q v')) (π r v) * _ = _
  rw [LinearIsometry.inner_map_map]
  rfl

/-! ### The algebra of matrix entries -/

omit [IsTopologicalGroup Q] [CompactSpace Q] in
/-- The matrix entries `q ↦ ξ(q w)` of a representation. -/
private def entrySet (ρ : Q →* (W →ₗᵢ[ℂ] W)) : Set C(Q, ℂ) :=
  {func | ∃ (form : W →ₗ[ℂ] ℂ) (w : W), ∀ q, func q = form (ρ q w)}

omit [IsTopologicalGroup Q] [CompactSpace Q] [FiniteDimensional ℂ W] in
/-- The complex conjugate of an entry is an entry, because of the conjugation `J`. -/
private lemma star_mem_entrySet (ρ : Q →* (W →ₗᵢ[ℂ] W)) (J : W → W)
    (hJ_add : ∀ w₁ w₂ : W, J (w₁ + w₂) = J w₁ + J w₂)
    (hJ_smul : ∀ (c : ℂ) (w : W), J (c • w) = starRingEnd ℂ c • J w)
    (hJ_inv : ∀ w : W, J (J w) = w) (hJ_comm : ∀ q w, J (ρ q w) = ρ q (J w))
    {func : C(Q, ℂ)} (hfunc : func ∈ entrySet ρ) : star func ∈ entrySet ρ := by
  obtain ⟨form, w, hw⟩ := hfunc
  refine ⟨{ toFun := fun x => starRingEnd ℂ (form (J x))
            map_add' := fun x y => by rw [hJ_add, map_add, map_add]
            map_smul' := fun scal x => by simp [hJ_smul] }, J w, fun q => ?_⟩
  change star (func q) = starRingEnd ℂ (form (J (ρ q (J w))))
  rw [hJ_comm, hJ_inv, hw]
  rfl

/-- The star subalgebra of `C(Q, ℂ)` generated by the matrix entries. -/
private noncomputable def entryAlgebra (ρ : Q →* (W →ₗᵢ[ℂ] W))
    (hstar : ∀ func ∈ entrySet ρ, star func ∈ entrySet ρ) : StarSubalgebra ℂ C(Q, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (entrySet ρ)
  star_mem' := by
    intro func hfunc
    refine Algebra.adjoin_induction (p := fun g _ => star g ∈ Algebra.adjoin ℂ (entrySet ρ))
      (fun g hg => Algebra.subset_adjoin (hstar g hg)) (fun scal => ?_) (fun g h _ _ hg hh => ?_)
      (fun g h _ _ hg hh => ?_) hfunc
    · have heq : star (algebraMap ℂ C(Q, ℂ) scal) = algebraMap ℂ C(Q, ℂ) (star scal) := by
        ext q; rfl
      rw [heq]
      exact Subalgebra.algebraMap_mem _ _
    · rw [star_add]
      exact Subalgebra.add_mem _ hg hh
    · rw [star_mul, mul_comm]
      exact Subalgebra.mul_mem _ hg hh

omit [IsTopologicalGroup Q] [CompactSpace Q] in
/-- The entries of a faithful representation separate points. -/
private lemma entryAlgebra_separatesPoints (ρ : Q →* (W →ₗᵢ[ℂ] W))
    (hρ : ∀ w : W, Continuous (fun q => ρ q w)) (hfaith : ∀ q, (∀ w : W, ρ q w = w) → q = 1)
    (hstar : ∀ func ∈ entrySet ρ, star func ∈ entrySet ρ) :
    (entryAlgebra ρ hstar).SeparatesPoints := by
  intro p q hpq
  by_contra hno
  apply hpq
  have hsame : ∀ w, ρ p w = ρ q w := by
    intro w
    refine (Module.finBasis ℂ W).ext_elem fun j => ?_
    by_contra hne
    let form : W →ₗ[ℂ] ℂ := (Module.finBasis ℂ W).coord j
    let entry : C(Q, ℂ) :=
      ⟨fun r => form (ρ r w), form.continuous_of_finiteDimensional.comp (hρ w)⟩
    exact hno ⟨entry, ⟨entry, Algebra.subset_adjoin ⟨form, w, fun r => rfl⟩, rfl⟩, hne⟩
  have hone : q⁻¹ * p = 1 := by
    refine hfaith _ fun w => ?_
    have hstep : ρ (q⁻¹ * p) w = ρ (q⁻¹ * q) w := by
      rw [map_mul, map_mul]
      exact congrArg (ρ q⁻¹) (hsame w)
    rw [hstep, inv_mul_cancel, map_one]
    rfl
  exact (inv_mul_eq_one.mp hone).symm

/-! ### The theorem for a compact group -/

/-- If there is no intertwiner from `V` to a tensor power of `W` of degree `k ≥ 1` except zero, then
each `q ↦ ⟨q v', v⟩` integrates to zero against products of `k ≥ 1` entries of `W`. -/
private lemma integral_entry_mul_prod_eq_zero [MeasurableSpace Q] [BorelSpace Q] (μ : Measure Q)
    [μ.IsHaarMeasure] (ρ : Q →* (W →ₗᵢ[ℂ] W)) (hρ : ∀ w : W, Continuous (fun q => ρ q w))
    (π : Q →* (V →ₗᵢ[ℂ] V)) (hπ : ∀ v : V, Continuous (fun q => π q v))
    (hzero : ∀ k : ℕ, 1 ≤ k → ∀ Ψ : V →ₗ[ℂ] PiTensorProduct ℂ (fun _ : Fin k => W),
      (∀ q v, Ψ (π q v) = tensorPowerRep ρ k q (Ψ v)) → ∀ v, Ψ v = 0)
    (v' v : V) (factors : List C(Q, ℂ)) (hmem : ∀ func ∈ factors, func ∈ entrySet ρ)
    (hlen : 1 ≤ factors.length) :
    ∫ q, inner ℂ (π q v') v * factors.prod q ∂μ = 0 := by
  choose form vec hvec using fun i : Fin factors.length => hmem factors[i] (List.getElem_mem i.2)
  let total : PiTensorProduct ℂ (fun _ : Fin factors.length => W) →ₗ[ℂ] ℂ :=
    PiTensorProduct.lift
      ((MultilinearMap.mkPiAlgebra ℂ (Fin factors.length) ℂ).compLinearMap form)
  have htotal : ∀ q, total (tensorPowerRep ρ factors.length q (PiTensorProduct.tprod ℂ vec)) =
      factors.prod q := by
    intro q
    have hprod : factors.prod q = (factors.map fun func => func q).prod := by
      clear hvec vec form hlen hmem total
      induction factors with
      | nil => simp
      | cons head tail ih => simp [ih]
    rw [hprod, ← Fin.prod_univ_fun_getElem]
    have hvec' : ∀ i : Fin factors.length, factors[i.1] q = form i (ρ q (vec i)) :=
      fun i => hvec i q
    simp [total, tensorPowerRep, PiTensorProduct.map_tprod, hvec']
  obtain ⟨Ψ, hΨ, hform⟩ := exists_averaged_intertwiner μ π hπ (tensorPowerRep ρ factors.length)
    (continuous_tensorPowerRep_entry ρ hρ _) v' (PiTensorProduct.tprod ℂ vec)
  have hval := hform total v
  rw [hzero _ hlen Ψ hΨ v, map_zero] at hval
  simp only [htotal] at hval
  exact hval.symm

/-- **Theorem of Burnside, Brauer and Chevalley for a compact group.** Let `W ≠ 0` be a faithful
finite-dimensional unitary representation of `Q` with a conjugation `J` that commutes with `Q`. Then
each nonzero unitary representation `V` has a nonzero intertwiner into a tensor power of `W` of
degree `k ≥ 1`. -/
theorem exists_tensor_power_intertwiner [Nontrivial W] [Nontrivial V]
    (ρ : Q →* (W →ₗᵢ[ℂ] W)) (J : W → W)
    (hρ : ∀ w : W, Continuous (fun q => ρ q w)) (hfaith : ∀ q, (∀ w : W, ρ q w = w) → q = 1)
    (hJ_add : ∀ w₁ w₂ : W, J (w₁ + w₂) = J w₁ + J w₂)
    (hJ_smul : ∀ (c : ℂ) (w : W), J (c • w) = starRingEnd ℂ c • J w)
    (hJ_inv : ∀ w : W, J (J w) = w) (hJ_comm : ∀ q w, J (ρ q w) = ρ q (J w))
    (π : Q →* (V →ₗᵢ[ℂ] V)) (hπ : ∀ v : V, Continuous (fun q => π q v)) :
    ∃ (k : ℕ) (_ : 1 ≤ k) (Ψ : V →ₗ[ℂ] PiTensorProduct ℂ (fun _ : Fin k => W)),
      (∃ v₀ : V, Ψ v₀ ≠ 0) ∧
      (∀ (q : Q) (v : V),
        Ψ (π q v) = PiTensorProduct.map (fun _ : Fin k => (ρ q).toLinearMap) (Ψ v)) := by
  classical
  by_contra hno
  have hzero : ∀ k : ℕ, 1 ≤ k → ∀ Ψ : V →ₗ[ℂ] PiTensorProduct ℂ (fun _ : Fin k => W),
      (∀ q v, Ψ (π q v) = tensorPowerRep ρ k q (Ψ v)) → ∀ v, Ψ v = 0 := by
    intro k hk Ψ hΨ v
    by_contra hv
    exact hno ⟨k, hk, Ψ, ⟨v, hv⟩, hΨ⟩
  let _ : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  let μ : Measure Q := Measure.haar
  have hstar : ∀ func ∈ entrySet ρ, star func ∈ entrySet ρ := fun func hfunc =>
    star_mem_entrySet ρ J hJ_add hJ_smul hJ_inv hJ_comm hfunc
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hprod := integral_entry_mul_prod_eq_zero μ ρ hρ π hπ hzero v₀ v₀
  let coefFn : C(Q, ℂ) := ⟨fun q => inner ℂ (π q v₀) v₀, (hπ v₀).inner continuous_const⟩
  have hint : ∀ func : C(Q, ℂ), Integrable (fun q => coefFn q * func q) μ := fun func =>
    integrable_of_continuous μ (coefFn.continuous.mul func.continuous)
  -- The functional `f ↦ ∫ ⟨q v₀, v₀⟩ f(q) dq` on continuous functions.
  let functional : C(Q, ℂ) →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun func => ∫ q, coefFn q * func q ∂μ
      map_add' := fun func₁ func₂ => by
        rw [← integral_add (hint func₁) (hint func₂)]
        exact integral_congr_ae (Filter.Eventually.of_forall fun q => by
          simp only [ContinuousMap.add_apply, mul_add])
      map_smul' := fun scal func => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun q => by
          simp only [ContinuousMap.smul_apply, smul_eq_mul]
          ring) }
    (‖coefFn‖ * μ.real Set.univ) (fun func => by
      have hbound : ∀ q, ‖coefFn q * func q‖ ≤ ‖coefFn‖ * ‖func‖ := fun q => by
        rw [norm_mul]
        exact mul_le_mul (coefFn.norm_coe_le_norm q) (func.norm_coe_le_norm q) (norm_nonneg _)
          (norm_nonneg _)
      calc ‖∫ q, coefFn q * func q ∂μ‖ ≤ ‖coefFn‖ * ‖func‖ * μ.real Set.univ :=
            norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hbound)
        _ = ‖coefFn‖ * μ.real Set.univ * ‖func‖ := by ring)
  have hfunctional : ∀ func, functional func = ∫ q, coefFn q * func q ∂μ := fun func => rfl
  -- It vanishes on the constant function, a combination of products of two entries.
  have hconst : functional 1 = 0 := by
    obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
    let onb := stdOrthonormalBasis ℂ W
    let entry : Fin (Module.finrank ℂ W) → C(Q, ℂ) := fun j =>
      ⟨fun q => inner ℂ (onb j) (ρ q w₀), continuous_const.inner (hρ w₀)⟩
    have hentry : ∀ j, entry j ∈ entrySet ρ := fun j =>
      ⟨(innerSL ℂ (onb j)).toLinearMap, w₀, fun q => rfl⟩
    have hsum : ((‖w₀‖ : ℂ) ^ 2) • (1 : C(Q, ℂ)) = ∑ j, [star (entry j), entry j].prod := by
      ext q
      have hparseval := onb.sum_inner_mul_inner (ρ q w₀) (ρ q w₀)
      rw [inner_self_eq_norm_sq_to_K, LinearIsometry.norm_map] at hparseval
      simp only [ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one,
        ContinuousMap.sum_apply, List.prod_cons, List.prod_nil, ContinuousMap.mul_apply,
        ContinuousMap.star_apply]
      refine hparseval.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
      congr 1
      exact (inner_conj_symm _ _).symm
    have hval : ((‖w₀‖ : ℂ) ^ 2) • functional 1 = 0 := by
      rw [← map_smul, hsum, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      refine hprod [star (entry j), entry j] (fun func hfunc => ?_) (by simp)
      rcases List.mem_pair.mp hfunc with rfl | rfl
      · exact hstar _ (hentry j)
      · exact hentry j
    refine (smul_eq_zero.mp hval).resolve_left ?_
    exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw₀))
  -- So it vanishes on the algebra of entries, which is dense.
  have halg : ∀ func ∈ Algebra.adjoin ℂ (entrySet ρ), functional func = 0 := by
    intro func hfunc
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hfunc
    refine Submodule.span_induction (p := fun g _ => functional g = 0) (fun g hg => ?_)
      (map_zero _) (fun g h _ _ hg hh => by rw [map_add, hg, hh, add_zero])
      (fun scal g _ hg => by rw [map_smul, hg, smul_zero]) hfunc
    obtain ⟨factors, hfactors, rfl⟩ := Submonoid.exists_list_of_mem_closure hg
    rcases Nat.eq_zero_or_pos factors.length with hlen | hlen
    · rw [List.length_eq_zero_iff.mp hlen, List.prod_nil]
      exact hconst
    · exact hprod factors hfactors hlen
  have hdense : (entryAlgebra ρ hstar).topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
      (entryAlgebra_separatesPoints ρ hρ hfaith hstar)
  have hall : ∀ func : C(Q, ℂ), functional func = 0 := by
    intro func
    have hclosure : func ∈ closure (entryAlgebra ρ hstar : Set C(Q, ℂ)) := by
      have htop : func ∈ (entryAlgebra ρ hstar).topologicalClosure := by
        rw [hdense]
        trivial
      exact htop
    exact closure_minimal (t := {g | functional g = 0}) (fun g hg => halg g hg)
      (isClosed_eq functional.continuous continuous_const) hclosure
  -- At the conjugate of `⟨q v₀, v₀⟩` its value is positive.
  have hpos : 0 < ∫ q, ‖coefFn q‖ ^ 2 ∂μ := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (1 : Q))
      (coefFn.continuous.norm.pow 2) (HasCompactSupport.of_compactSpace _)
      (fun q => by positivity) ?_
    have hone : coefFn 1 = inner ℂ v₀ v₀ := by
      change inner ℂ (π 1 v₀) v₀ = inner ℂ v₀ v₀
      rw [map_one]
      rfl
    rw [hone]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (inner_self_ne_zero.mpr hv₀))
  have hvalue := hall (star coefFn)
  rw [hfunctional] at hvalue
  have hsquare : ∀ q, coefFn q * (star coefFn) q = ((‖coefFn q‖ ^ 2 : ℝ) : ℂ) := by
    intro q
    rw [ContinuousMap.star_apply]
    exact (Complex.mul_conj' _).trans (by push_cast; rfl)
  simp only [hsquare] at hvalue
  rw [integral_complex_ofReal] at hvalue
  exact hpos.ne' (Complex.ofReal_eq_zero.mp hvalue)

end General

/-! ### The effective symmetry group of a model -/

/-- The effective group of a model has an element other than `1`. -/
private lemma exists_effectiveGroup_ne_one (M : PCMGroupRep) :
    ∃ q : EffectiveGroup M.G, q ≠ 1 := by
  obtain ⟨g, hg⟩ := M.exists_ne_one
  refine ⟨QuotientGroup.mk (g, 1), fun hone => hg ?_⟩
  exact ((QuotientGroup.eq_one_iff _).mp hone).1

/-- Classical compact-group Brauer–Burnside–Chevalley theorem (`§5.3`): every irreducible
representation of the effective group occurs in a tensor power of degree `k ≥ 1` of a faithful
unitary representation `W` with a conjugation `J` that commutes with the group. -/
theorem brauer_burnside_compact_proof :
    ∀ (M : PCMGroupRep)
      (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
      (ρW : EffectiveGroup M.G →* (W →ₗᵢ[ℂ] W))
      (J : W → W),
      (∀ w : W, Continuous (fun q : EffectiveGroup M.G => ρW q w)) →
      (∀ q : EffectiveGroup M.G, (∀ w : W, ρW q w = w) → q = 1) →
      (∀ w₁ w₂ : W, J (w₁ + w₂) = J w₁ + J w₂) →
      (∀ (c : ℂ) (w : W), J (c • w) = starRingEnd ℂ c • J w) →
      (∀ w : W, J (J w) = w) →
      (∀ q w, J (ρW q w) = ρW q (J w)) →
      ∀ π : EffectiveIrrep M,
        ∃ (k : ℕ) (_ : 1 ≤ k)
          (Ψ : π.V →ₗ[ℂ] PiTensorProduct ℂ (fun _ : Fin k => W)),
          (∃ v₀ : π.V, Ψ v₀ ≠ 0) ∧
          (∀ (q : EffectiveGroup M.G) (v : π.V),
            Ψ (π.rep q v) = PiTensorProduct.map (fun _ : Fin k => (ρW q).toLinearMap) (Ψ v)) := by
  intro M W _ _ _ ρW J hρ hfaith hJ_add hJ_smul hJ_inv hJ_comm π
  have : Nontrivial W := by
    by_contra htriv
    rw [not_nontrivial_iff_subsingleton] at htriv
    obtain ⟨q, hq⟩ := exists_effectiveGroup_ne_one M
    exact hq (hfaith q fun w => Subsingleton.elim _ _)
  exact exists_tensor_power_intertwiner ρW J hρ hfaith hJ_add hJ_smul hJ_inv hJ_comm π.rep
    π.rep_continuous

end PCMMassGap.Proofs
