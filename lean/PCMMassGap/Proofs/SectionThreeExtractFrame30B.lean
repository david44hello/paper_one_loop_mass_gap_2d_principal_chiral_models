-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeExtractChart30B
public import PCMMassGap.Proofs.SectionThreeExtractFam30B
import Mathlib

/-!
# Section 3, extraction: the adjoint action in the Lie frame

The adjoint action is orthogonal in the frame, and it carries `expG` and the relative chart along. The
quadratic `S_0` and the lists of invariant tensors do not change under `q ↦ u q v`, nor under a symmetry
of the square.
-/

@[expose] public section

namespace PCMMassGap

namespace Extract

open scoped BigOperators Matrix ContDiff
open Classical

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-! ### 1. Coordinates -/

lemma frobInner_sum_right' {N : ℕ} {ι : Type*} (s : Finset ι) (B : Matrix (Fin N) (Fin N) ℂ)
    (X : ι → Matrix (Fin N) (Fin N) ℂ) : frobInner B (∑ i ∈ s, X i) = ∑ i ∈ s, frobInner B (X i) :=
  map_sum (pairL B) X s

lemma frobInner_symm' {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) : frobInner X Y = frobInner Y X := by
  unfold frobInner
  rw [← Complex.conj_re, ← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

lemma lie_eq (y : Fin M.dim → ℝ) : lie T y = ∑ a, y a • T a :=
  Finset.sum_congr rfl fun a _ => Complex.coe_smul (y a) (T a)

lemma frobInner_lie (B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (y : Fin M.dim → ℝ) :
    frobInner B (lie T y) = ∑ a, y a * frobInner B (T a) := by
  rw [lie_eq, frobInner_sum_right']
  exact Finset.sum_congr rfl fun a _ => frobInner_smul_right' _ _ _

lemma coord_lie (hT : IsLieFrame M T) (y : Fin M.dim → ℝ) (a : Fin M.dim) :
    frobInner (T a) (lie T y) = y a := by
  rw [frobInner_lie]
  simp [hT.orth]

lemma lie_mem_span (y : Fin M.dim → ℝ) : lie T y ∈ Submodule.span ℝ (Set.range T) := by
  rw [lie_eq]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

lemma lie_coord (hT : IsLieFrame M T) {X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (hX : X ∈ Submodule.span ℝ (Set.range T)) : lie T (fun a => frobInner (T a) X) = X := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hX
  have h1 : X = lie T c := by rw [lie_eq]; exact hc.symm
  rw [h1]
  congr 1
  funext a
  exact coord_lie hT c a

lemma frobInner_lie_lie (hT : IsLieFrame M T) (y z : Fin M.dim → ℝ) :
    frobInner (lie T y) (lie T z) = ∑ a, y a * z a := by
  rw [frobInner_lie]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [frobInner_symm', coord_lie hT, mul_comm]

lemma frobInner_conj {N : ℕ} (U X Y : Matrix (Fin N) (Fin N) ℂ) :
    frobInner X (U * Y * Uᴴ) = frobInner (Uᴴ * X * U) Y := by
  unfold frobInner
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    ← mul_assoc, ← mul_assoc, Matrix.trace_mul_comm]
  simp only [mul_assoc]

/-! ### 2. The adjoint action -/

/-- The adjoint action preserves the Lie algebra. -/
lemma ad_mem_span (hT : IsLieFrame M T) (g : M.G) {X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (hX : X ∈ Submodule.span ℝ (Set.range T)) :
    M.ρ g * X * (M.ρ g)ᴴ ∈ Submodule.span ℝ (Set.range T) := by
  have hy := lie_coord hT hX
  set y := fun a => frobInner (T a) X
  refine hT.mem_span _ ?_ fun t => ⟨g * expG M T (t • y) * g⁻¹, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← hy,
      IsLieFrame.lie_skew hT, Matrix.neg_mul, Matrix.mul_neg, ← mul_assoc]
  · have h1 : M.ρ g * (M.ρ g)ᴴ = 1 := rho_mul_conjTranspose M g
    have h2 : IsUnit (M.ρ g) := IsUnit.of_mul_eq_one _ h1
    have h3 : (M.ρ g)⁻¹ = (M.ρ g)ᴴ := Matrix.inv_eq_right_inv h1
    have h4 : (t : ℂ) • (M.ρ g * X * (M.ρ g)ᴴ) = M.ρ g * ((t : ℂ) • X) * (M.ρ g)⁻¹ := by
      rw [h3, Matrix.mul_smul, Matrix.smul_mul]
    have h5 : lie T (t • y) = (t : ℂ) • X := by
      rw [← hy, ← lieL_apply, map_smul, lieL_apply]
      exact (Complex.coe_smul t _).symm
    rw [h4, Matrix.exp_conj _ _ h2, h3, map_mul, map_mul, hT.rho_expG, rho_star, ← h5]
    rfl

lemma adCoord_eq (g : M.G) (a b : Fin M.dim) :
    adCoord M T g a b = frobInner (T a) (M.ρ g * T b * (M.ρ g)ᴴ) := rfl

lemma adCoord_inv (g : M.G) (a b : Fin M.dim) : adCoord M T g⁻¹ a b = adCoord M T g b a := by
  rw [adCoord_eq, adCoord_eq, ← rho_star, Matrix.conjTranspose_conjTranspose, frobInner_symm',
    frobInner_conj]

/-- The adjoint action on coordinates. -/
noncomputable def adVec (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (g : M.G)
    (y : Fin M.dim → ℝ) (a : Fin M.dim) : ℝ := ∑ b, adCoord M T g a b * y b

lemma lie_adVec (hT : IsLieFrame M T) (g : M.G) (y : Fin M.dim → ℝ) :
    lie T (adVec T g y) = M.ρ g * lie T y * (M.ρ g)ᴴ := by
  rw [← lie_coord hT (ad_mem_span hT g (lie_mem_span y))]
  congr 1
  funext a
  rw [frobInner_conj, frobInner_lie]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [adCoord_eq, frobInner_conj, mul_comm]

lemma expG_adVec (hT : IsLieFrame M T) (g : M.G) (y : Fin M.dim → ℝ) :
    expG M T (adVec T g y) = g * expG M T y * g⁻¹ := by
  apply M.ρ_faithful
  have h1 : M.ρ g * (M.ρ g)ᴴ = 1 := rho_mul_conjTranspose M g
  have h2 : IsUnit (M.ρ g) := IsUnit.of_mul_eq_one _ h1
  have h3 : (M.ρ g)⁻¹ = (M.ρ g)ᴴ := Matrix.inv_eq_right_inv h1
  have h4 : M.ρ (expG M T (adVec T g y)) = NormedSpace.exp (lie T (adVec T g y)) := hT.rho_expG _
  have h5 : M.ρ (expG M T y) = NormedSpace.exp (lie T y) := hT.rho_expG _
  rw [h4, lie_adVec hT, ← h3, Matrix.exp_conj _ _ h2, h3, map_mul, map_mul, h5, rho_star]

lemma adVec_dot (hT : IsLieFrame M T) (g : M.G) (y z : Fin M.dim → ℝ) :
    ∑ a, adVec T g y a * adVec T g z a = ∑ a, y a * z a := by
  rw [← frobInner_lie_lie hT, ← frobInner_lie_lie hT, lie_adVec hT, lie_adVec hT, frobInner_conj]
  have h1 := M.ρ_unitary g
  congr 1
  calc (M.ρ g)ᴴ * (M.ρ g * lie T y * (M.ρ g)ᴴ) * M.ρ g
      = ((M.ρ g)ᴴ * M.ρ g) * lie T y * ((M.ρ g)ᴴ * M.ρ g) := by simp only [mul_assoc]
    _ = lie T y := by rw [h1, one_mul, mul_one]

/-! ### 3. Invariance of the chart, of `S_0` and of the lists -/

lemma relMat_spin (u v : M.G) (q : LatticeSite → M.G) (x : LatticeSite) :
    M.ρ (u * q x * v) * (M.ρ (u * q (0, 0) * v))ᴴ - 1 =
      M.ρ u * (M.ρ (q x) * (M.ρ (q (0, 0)))ᴴ - 1) * (M.ρ u)ᴴ := by
  rw [rho_rel, rho_rel, mul_sub, sub_mul, mul_one, rho_mul_conjTranspose, rho_star M u, ← map_mul, ← map_mul]
  congr 2
  group

lemma relCoord_spin (hT : IsLieFrame M T) (u v : M.G) (q : LatticeSite → M.G) (x : LatticeSite) :
    relCoord M T (fun x => u * q x * v) x = adVec T u (relCoord M T q x) := by
  funext a
  have h1 : relCoord M T (fun x => u * q x * v) x a = frobInner (T a)
      (M.ρ u * (M.ρ (q x) * (M.ρ (q (0, 0)))ᴴ - 1) * (M.ρ u)ᴴ) := by
    unfold relCoord; rw [relMat_spin]
  have h2 : (M.ρ u)ᴴ * T a * M.ρ u ∈ Submodule.span ℝ (Set.range T) := by
    have h := ad_mem_span hT u⁻¹ (Submodule.subset_span (Set.mem_range_self a))
    rwa [← rho_star, Matrix.conjTranspose_conjTranspose] at h
  rw [h1, frobInner_conj, ← lie_coord hT h2, frobInner_symm', frobInner_lie]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [adCoord_eq, frobInner_conj, frobInner_symm' (T b)]
  congr 1
  exact frobInner_symm' _ _

lemma compS_spin (hT : IsLieFrame M T) (u v : M.G) (q : LatticeSite → M.G) :
    compS M T (fun x => u * q x * v) = compS M T q := by
  unfold compS
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [relCoord_spin hT]
  have h := adVec_dot hT u (relCoord M T q e) (relCoord M T q e)
  simpa only [sq] using h

lemma quadPacket_spin (hT : IsLieFrame M T) (u v : M.G) (q : LatticeSite → M.G) (rs : LatticeSite × LatticeSite) :
    quadPacket M T (fun x => u * q x * v) rs = quadPacket M T q rs := by
  unfold quadPacket
  rw [compS_spin hT]
  congr 2
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [relCoord_spin hT, relCoord_spin hT]
  exact adVec_dot hT u _ _

lemma evalQuad_spin (hT : IsLieFrame M T) {σ : ℝ} (c : FullQuadCoeffSpace σ) (mask : ℝ → Prop) (u v : M.G)
    (q : LatticeSite → M.G) : evalQuad T c mask (fun x => u * q x * v) = evalQuad T c mask q := by
  unfold evalQuad; simp only [quadPacket_spin hT]

/-- For a finite set of paths, the sum over all colors of an invariant list is invariant. -/
lemma sum_color_spin (hT : IsLieFrame M T) {n : ℕ} {σ : ℝ} {c : ColorList M n σ} (hc : c.IsInvariant T)
    (r : Fin n → LatticeSite) (u v : M.G) (q : LatticeSite → M.G) :
    ∑ a : Fin n → Fin M.dim, c.coeff (a, r) * ∏ i, relCoord M T (fun x => u * q x * v) (r i) (a i) =
      ∑ a : Fin n → Fin M.dim, c.coeff (a, r) * ∏ i, relCoord M T q (r i) (a i) := by
  have h1 : ∀ a : Fin n → Fin M.dim, ∏ i, relCoord M T (fun x => u * q x * v) (r i) (a i) =
      ∑ b : Fin n → Fin M.dim, ∏ i, adCoord M T u (a i) (b i) * relCoord M T q (r i) (b i) := fun a => by
    simp only [relCoord_spin hT, adVec]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← hc.1 u⁻¹ r b, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [adCoord_inv]
  rw [Finset.prod_mul_distrib]
  ring

/-! ### 4. Symmetries of the square -/

lemma rel_sym (B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (q : LatticeSite → M.G) (g : Fin 8) (x : LatticeSite) :
    rel M B x (fun z => q (squareSym g z)) = rel M B (squareSym g x) q := by
  unfold rel; simp only [sym_zero]

lemma relCoord_eq_rel (q : LatticeSite → M.G) (x : LatticeSite) (a : Fin M.dim) :
    relCoord M T q x a = rel M (T a) x q := rfl

lemma relCoord_sym (q : LatticeSite → M.G) (g : Fin 8) (x : LatticeSite) (a : Fin M.dim) :
    relCoord M T (fun z => q (squareSym g z)) x a = relCoord M T q (squareSym g x) a :=
  rel_sym (T a) q g x

lemma compS_sym (q : LatticeSite → M.G) (g : Fin 8) :
    compS M T (fun z => q (squareSym g z)) = compS M T q := by
  unfold compS
  congr 1
  simp only [relCoord_sym]
  refine Finset.sum_equiv (symEquiv g) (fun e => ?_) fun e _ => rfl
  change e ∈ unitSteps2D ↔ squareSym g e ∈ unitSteps2D
  rcases e with ⟨a, b⟩
  fin_cases g <;> simp only [squareSym, unitSteps2D, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] <;>
    omega

lemma quadPacket_sym (q : LatticeSite → M.G) (g : Fin 8) (rs : LatticeSite × LatticeSite) :
    quadPacket M T (fun z => q (squareSym g z)) rs = quadPacket M T q rs := by
  unfold quadPacket
  rw [compS_sym]
  congr 2
  simp only [relCoord_sym]
  exact sum_turn g fun f => ∑ a, relCoord M T q (f rs.1) a * relCoord M T q (f rs.2) a

end Extract

end PCMMassGap
