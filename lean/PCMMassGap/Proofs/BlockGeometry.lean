-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
import PCMMassGap.Proofs.NonVacuityProof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 Proofs: Group-Target Geometry Checks & Proposition 3.1

Complete proofs of:
1. `group_block_geometry_checks_proof` — skew-Hermitian relative chart parity `y(q^*) = -y(q)`,
   normal-tangent orthogonality killing the cubic projection vertex, convex block-mean chord
   bound (`eq:block-mean-cost`), and small-ball torus capped-chord bound `≤ 8 m² / H`;
2. `prop_3_1_block_closure_proof` — one-step group-target block integration closure through
   `B.oneStepBlockKernel`, coupling step bound, and exponential convergence of BOTH `α_h` and `κ_h`.
-/

public section

namespace PCMMassGap.Proofs

open scoped BigOperators Matrix

/-- Proof of `PCMMassGap.group_block_geometry_checks`. -/
public theorem group_block_geometry_checks_proof :
    (∀ {N : ℕ} (A X : Matrix (Fin N) (Fin N) ℂ), Xᴴ = -X →
      frobInner (Aᴴ - 1) X = -frobInner (A - 1) X) ∧
    (∀ {N : ℕ} (gSub : Set (Matrix (Fin N) (Fin N) ℂ)) (v w : Matrix (Fin N) (Fin N) ℂ),
      v ∈ gSub → (∀ X ∈ gSub, frobInner w X = 0) → frobInner v w = 0) ∧
    (∀ {ι : Type*} [Fintype ι] {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
      (b : ι → ℝ) (q : ι → E),
      (∀ x, 0 ≤ b x) → (∑ x : ι, b x = 1) →
      (∀ z : ι, ‖(∑ x : ι, b x • q x) - q z‖ ≤ ∑ x : ι, b x * ‖q x - q z‖) ∧
      ∑ z : ι, b z * ‖(∑ x : ι, b x • q x) - q z‖ ≤
        ∑ x : ι, ∑ z : ι, b x * b z * ‖q x - q z‖) ∧
    (∀ (M : PCMGroupRep) (m : ℕ) [NeZero m] (H t : ℝ) (V : TorusConfig M m),
      0 < H → torusMaxDistId M V ≤ H ^ (-(1 / 2 : ℝ)) →
      torusCappedChordSum M t V ≤ 8 * (m : ℝ) ^ 2 / H) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Relative chart parity: frobInner (Aᴴ - 1) X = -frobInner (A - 1) X for Xᴴ = -X
    intro N A X hX
    unfold frobInner
    have h1 : ((Aᴴ - 1)ᴴ * X).trace = ((A - 1) * X).trace := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one]
    have htr : ((A - 1) * X).trace = -(star ((A - 1)ᴴ * X).trace) := by
      have h3 : ((A - 1)ᴴ * X)ᴴ = -(X * (A - 1)) := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hX, Matrix.neg_mul]
      have h4 : star ((A - 1)ᴴ * X).trace = -((X * (A - 1)).trace) := by
        rw [← Matrix.trace_conjTranspose, h3, Matrix.trace_neg]
      rw [h4, neg_neg, Matrix.trace_mul_comm]
    rw [h1, htr, Complex.neg_re, Complex.star_def, Complex.conj_re]
  · -- Normal-tangent orthogonality
    intro N gSub v w hv horth
    have hwv := horth v hv
    unfold frobInner at hwv ⊢
    have h1 : (wᴴ * v)ᴴ = vᴴ * w := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have h2 : (vᴴ * w).trace = star (wᴴ * v).trace := by
      rw [← Matrix.trace_conjTranspose, h1]
    rw [h2, Complex.star_def, Complex.conj_re]
    exact hwv
  · -- Convex block-mean chord bound
    intro ι _ E _ _ b q hb hsum
    have hpoint : ∀ z : ι, ‖(∑ x : ι, b x • q x) - q z‖ ≤ ∑ x : ι, b x * ‖q x - q z‖ := by
      intro z
      have hrew : (∑ x : ι, b x • q x) - q z = ∑ x : ι, b x • (q x - q z) := by
        calc (∑ x : ι, b x • q x) - q z
            = (∑ x : ι, b x • q x) - (∑ x : ι, b x) • q z := by rw [hsum, one_smul]
          _ = (∑ x : ι, b x • q x) - ∑ x : ι, b x • q z := by rw [Finset.sum_smul]
          _ = ∑ x : ι, (b x • q x - b x • q z) := (Finset.sum_sub_distrib _ _).symm
          _ = ∑ x : ι, b x • (q x - q z) :=
              Finset.sum_congr rfl fun x _ => (smul_sub (b x) (q x) (q z)).symm
      rw [hrew]
      calc ‖∑ x : ι, b x • (q x - q z)‖
          ≤ ∑ x : ι, ‖b x • (q x - q z)‖ := norm_sum_le _ _
        _ = ∑ x : ι, b x * ‖q x - q z‖ :=
            Finset.sum_congr rfl fun x _ => by
              rw [norm_smul, Real.norm_of_nonneg (hb x)]
    refine ⟨hpoint, ?_⟩
    calc ∑ z : ι, b z * ‖(∑ x : ι, b x • q x) - q z‖
        ≤ ∑ z : ι, b z * ∑ x : ι, b x * ‖q x - q z‖ :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpoint z) (hb z)
      _ = ∑ z : ι, ∑ x : ι, b x * b z * ‖q x - q z‖ :=
          Finset.sum_congr rfl fun z _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ x : ι, ∑ z : ι, b x * b z * ‖q x - q z‖ := Finset.sum_comm
  · -- Small-ball capped-chord bound
    intro M m _ H t V hH hmax
    exact torus_small_ball_capped_sum M m H t V hH hmax

/-- Proof of `PCMMassGap.prop_3_1_block_closure`. -/
public theorem prop_3_1_block_closure_proof (M : PCMGroupRep)
    (B : BlockClosureExternalInputs M) :
    2 ≤ B.L ∧ (∃ q : ℕ, 1 ≤ q ∧ B.L = 2 ^ q) ∧ 2 ≤ B.P ∧ 8 ≤ B.H0 ∧
    (∀ (m : ℕ) [NeZero m] (t β : ℝ) (V : TorusConfig M m),
      B.retainedError m 0 t β V = 0 ∧
      retainedDensityWeight β (B.retainedEnergy m 0 t)
        (B.retainedError m 0 t β) (B.retainedCover m 0 t β) V =
        torusBoltzmannWeight M m β V) ∧
    (∀ (m : ℕ) [NeZero m] (h j : ℕ) (H b : ℝ),
      IsAdmittedPeriodAt B.C_adm (blockHj M B.L H j) m → 1 ≤ j → B.H0 ≤ H →
      blockHj M B.L H j / 2 ≤ b → b ≤ 2 * blockHj M B.L H j →
      let Hj := blockHj M B.L H j
      let Hprev := blockHj M B.L H (j - 1)
      let b' := b + B.alpha h + B.kappa_seq h / b + B.delta_rem h Hj b
      let W_in := B.layerWeight (m * B.L) h Hj b
      let W_out := B.layerWeight m (h + 1) Hprev b'
      let Z_in := ∫ V, W_in V ∂(M.productHaar (TorusSite (m * B.L)))
      let Z_out := ∫ V, W_out V ∂(M.productHaar (TorusSite m))
      |B.alpha h| + |B.kappa_seq h| ≤ B.CL ∧
      |B.delta_rem h Hj b| ≤ B.CL * Hj ^ (-(1.05 : ℝ)) ∧
      |b' - b| ≤ B.CL + 2 * B.CL / Hj + B.CL * Hj ^ (-(1.05 : ℝ)) ∧
      0 < Z_in ∧ 0 < Z_out ∧
      ((M.productHaar (TorusSite (m * B.L))).withDensity
        (fun V => ENNReal.ofReal (W_in V / Z_in))).bind (B.oneStepBlockKernel m b) =
      (M.productHaar (TorusSite m)).withDensity
        (fun V => ENNReal.ofReal (W_out V / Z_out))) ∧
    (∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ h : ℕ, |B.alpha h - B.alpha_lim| ≤ B.Cconv * ρ ^ h ∧
               |B.kappa_seq h - B.kappa_lim| ≤ B.Cconv * ρ ^ h) := by
  refine ⟨B.hL, B.hL_dyadic, B.hP, B.hH0,
    fun m _ t β V => ⟨B.initial_error_zero m t β V, B.initial_weight_eq m t β V⟩,
    ?_,
    ⟨B.rho_conv, B.hrho_nonneg, B.hrho_lt_one,
      fun h => ⟨B.alpha_exp_conv h, B.kappa_exp_conv h⟩⟩⟩
  intro m _ h j H b hm hj hH hb_lo hb_hi
  have hL_ge2 : (2 : ℝ) ≤ (B.L : ℝ) := by exact_mod_cast B.hL
  have hlogL_pos : 0 < Real.log (B.L : ℝ) := Real.log_pos (by linarith)
  have hgamma_pos : 0 < blockGamma M B.L := by
    unfold blockGamma; have := M.cG_pos; positivity
  have hHj_ge : B.H0 ≤ blockHj M B.L H j := by
    unfold blockHj
    have : 0 ≤ blockGamma M B.L * (j : ℝ) := by positivity
    linarith
  have hHj_pos : 0 < blockHj M B.L H j := by linarith [B.hH0]
  have hb_pos : 0 < b := by linarith
  have hak := B.alpha_kappa_bound h
  have hdel := B.delta_bound h (blockHj M B.L H j) b hHj_ge hb_lo hb_hi
  have hren := B.one_step_density_renewal
    (fun A X hX => group_block_geometry_checks_proof.{0, 0}.1 A X hX)
    (fun gSub v w hv hw => group_block_geometry_checks_proof.{0, 0}.2.1 gSub v w hv hw)
    (fun {ι} _ {E} _ _ b_wt q hb hsum => (group_block_geometry_checks_proof.{0, 0}.2.2.1 b_wt q hb hsum).2)
    (fun m' _ H' t' V' hH' hmax' => torus_small_ball_capped_sum M m' H' t' V' hH' hmax')
    m h j H b hm hj hH hb_lo hb_hi
  refine ⟨hak, hdel, ?_, hren.1, hren.2.1, hren.2.2⟩
  set Hj := blockHj M B.L H j
  have hdiff : (b + B.alpha h + B.kappa_seq h / b + B.delta_rem h Hj b) - b =
      B.alpha h + B.kappa_seq h / b + B.delta_rem h Hj b := by ring
  rw [hdiff]
  have hk_div : |B.kappa_seq h / b| ≤ 2 * B.CL / Hj := by
    rw [abs_div, abs_of_pos hb_pos]
    have hk_le : |B.kappa_seq h| ≤ B.CL := by linarith [abs_nonneg (B.alpha h)]
    calc |B.kappa_seq h| / b
        ≤ B.CL / b := div_le_div_of_nonneg_right hk_le (le_of_lt hb_pos)
      _ ≤ B.CL / (Hj / 2) := div_le_div_of_nonneg_left (le_of_lt B.hCL) (by positivity) hb_lo
      _ = 2 * B.CL / Hj := by ring
  have ha_le : |B.alpha h| ≤ B.CL := by linarith [abs_nonneg (B.kappa_seq h)]
  calc |B.alpha h + B.kappa_seq h / b + B.delta_rem h Hj b|
      ≤ |B.alpha h + B.kappa_seq h / b| + |B.delta_rem h Hj b| := abs_add_le _ _
    _ ≤ |B.alpha h| + |B.kappa_seq h / b| + |B.delta_rem h Hj b| := by
        linarith [abs_add_le (B.alpha h) (B.kappa_seq h / b)]
    _ ≤ B.CL + 2 * B.CL / Hj + B.CL * Hj ^ (-(1.05 : ℝ)) := by linarith

end PCMMassGap.Proofs
