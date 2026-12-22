-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Constructions.Pi
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Proofs.GroupObservationKernel
public import PCMMassGap.Proofs.TorusBlockKernels
public import PCMMassGap.Proofs.AncestralBlockKernels
public import PCMMassGap.Proofs.BlockEdgeMarginal

/-!
# Concrete `iterated_block_edge_marginal` Proof for Section 3 & 5.1/5.3

Proves that iterating the concrete Section 3 two-branch torus block kernel
`oneStepTorusObsKernel` `N` times along ANY running coupling trajectory `bSeq : ℕ → ℝ`
factors across the `m²` disjoint `L^N × L^N` ancestral blocks as the exact product measure
`Measure.pi (fun Y => ancestralBlockKernel ... N (readTorusAncestralBlock m L N Y V))`,
and deduces the exact two-site edge expectation identity `iterated_block_edge_marginal_concrete`
(matching `BlockClosureExternalInputs.iterated_block_edge_marginal` verbatim) for every
translation-invariant probability measure `μ`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-! ### 1. Exact Bijection `(Σ Y : TorusSite m, Fin L × Fin L) ≃ TorusSite (m * L)` -/

/-- Exact partition of `(ℤ / (m L) ℤ)²` into `m²` disjoint `L × L` blocks indexed by
`Y ∈ (ℤ / mℤ)²` and `p ∈ Fin L × Fin L`. -/
def torusBlockEquiv (m L : ℕ) [NeZero m] [NeZero L] :
    (Σ _ : TorusSite m, Fin L × Fin L) ≃ TorusSite (m * L) where
  toFun := fun ⟨Y, p⟩ =>
    (((Y.1.val * L + p.1.val : ℕ) : ZMod (m * L)),
     ((Y.2.val * L + p.2.val : ℕ) : ZMod (m * L)))
  invFun := fun Z =>
    have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
    ⟨((Z.1.val / L : ℕ), (Z.2.val / L : ℕ)),
     (⟨Z.1.val % L, Nat.mod_lt _ hL⟩, ⟨Z.2.val % L, Nat.mod_lt _ hL⟩)⟩
  left_inv := by
    rintro ⟨⟨Y1, Y2⟩, ⟨p1, p2⟩⟩
    have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
    have h1lt : Y1.val * L + p1.val < m * L := by
      have hY1 : Y1.val + 1 ≤ m := Y1.val_lt
      have hmul : (Y1.val + 1) * L ≤ m * L := Nat.mul_le_mul_right L hY1
      linarith [p1.isLt]
    have h2lt : Y2.val * L + p2.val < m * L := by
      have hY2 : Y2.val + 1 ≤ m := Y2.val_lt
      have hmul : (Y2.val + 1) * L ≤ m * L := Nat.mul_le_mul_right L hY2
      linarith [p2.isLt]
    have hv1 : (((Y1.val * L + p1.val : ℕ) : ZMod (m * L))).val = Y1.val * L + p1.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt h1lt]
    have hv2 : (((Y2.val * L + p2.val : ℕ) : ZMod (m * L))).val = Y2.val * L + p2.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt h2lt]
    have hd1 : (Y1.val * L + p1.val) / L = Y1.val := by
      rw [mul_comm Y1.val L, Nat.mul_add_div hL, Nat.div_eq_of_lt p1.isLt, add_zero]
    have hd2 : (Y2.val * L + p2.val) / L = Y2.val := by
      rw [mul_comm Y2.val L, Nat.mul_add_div hL, Nat.div_eq_of_lt p2.isLt, add_zero]
    have hm1 : (Y1.val * L + p1.val) % L = p1.val := by
      rw [mul_comm Y1.val L, Nat.mul_add_mod, Nat.mod_eq_of_lt p1.isLt]
    have hm2 : (Y2.val * L + p2.val) % L = p2.val := by
      rw [mul_comm Y2.val L, Nat.mul_add_mod, Nat.mod_eq_of_lt p2.isLt]
    refine Sigma.ext ?_ (heq_of_eq ?_)
    · ext
      · dsimp only; rw [hv1, hd1, ZMod.natCast_zmod_val]
      · dsimp only; rw [hv2, hd2, ZMod.natCast_zmod_val]
    · ext
      · dsimp only; rw [hv1, hm1]
      · dsimp only; rw [hv2, hm2]
  right_inv := by
    rintro ⟨Z1, Z2⟩
    have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
    have h1lt : Z1.val / L < m := by
      rw [Nat.div_lt_iff_lt_mul hL]; exact Z1.val_lt
    have h2lt : Z2.val / L < m := by
      rw [Nat.div_lt_iff_lt_mul hL]; exact Z2.val_lt
    have hv1 : (((Z1.val / L : ℕ) : ZMod m)).val = Z1.val / L := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt h1lt]
    have hv2 : (((Z2.val / L : ℕ) : ZMod m)).val = Z2.val / L := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt h2lt]
    ext
    · dsimp only
      rw [hv1, mul_comm (Z1.val / L) L, Nat.div_add_mod, ZMod.natCast_zmod_val]
    · dsimp only
      rw [hv2, mul_comm (Z2.val / L) L, Nat.div_add_mod, ZMod.natCast_zmod_val]

/-! ### 2. Reading an `L^N × L^N` Ancestral Block on a Torus -/

/-- Exact arithmetic identity `torusDim m L N = m * L ^ N`. -/
public lemma torusDim_eq_mul_pow (m L : ℕ) : ∀ N : ℕ, torusDim m L N = m * L ^ N
  | 0 => by simp [torusDim]
  | N + 1 => by
    simp only [torusDim, torusDim_eq_mul_pow m L N, pow_succ, mul_assoc]

/-- Read the `L^N × L^N` ancestral block at coarse torus site `Y ∈ (ℤ / mℤ)²` from a
microscopic torus configuration on `(ℤ / (torusDim m L N) ℤ)²`. -/
def readTorusAncestralBlock {M : PCMGroupRep} (m L : ℕ) [NeZero m] [NeZero L]
    (N : ℕ) (Y : TorusSite m) (V : TorusConfig M (torusDim m L N)) :
    AncestralSite L N → M.G :=
  fun r =>
    V (((Y.1.val * L ^ N + r.1.val : ℕ) : ZMod (torusDim m L N)),
       ((Y.2.val * L ^ N + r.2.val : ℕ) : ZMod (torusDim m L N)))

/-- Composing `readTorusAncestralBlock` at depth `N` with `readTorusBlock` at the finest scale
matches `readAncestralSubBlock` at the bottom of an `L^{N+1} × L^{N+1}` block! -/
private lemma readTorusBlock_readTorusAncestralBlock_step
    {M : PCMGroupRep} (m L : ℕ) [NeZero m] [NeZero L]
    (N : ℕ) (Y : TorusSite m) (p : Fin L × Fin L)
    (V : TorusConfig M (torusDim m L (N + 1))) :
    readTorusAncestralBlock (m * L) L N (torusBlockEquiv m L ⟨Y, p⟩)
      (fun Z => V ((Z.1.val : ℕ), (Z.2.val : ℕ))) =
    readAncestralSubBlock L N p (readTorusAncestralBlock m L (N + 1) Y V) := by
  funext ⟨r1, r2⟩
  have h1lt : Y.1.val * L + p.1.val < m * L := by
    have hY1 : Y.1.val + 1 ≤ m := Y.1.val_lt
    have hmul : (Y.1.val + 1) * L ≤ m * L := Nat.mul_le_mul_right L hY1
    linarith [p.1.isLt]
  have h2lt : Y.2.val * L + p.2.val < m * L := by
    have hY2 : Y.2.val + 1 ≤ m := Y.2.val_lt
    have hmul : (Y.2.val + 1) * L ≤ m * L := Nat.mul_le_mul_right L hY2
    linarith [p.2.isLt]
  have hv1 : (((Y.1.val * L + p.1.val : ℕ) : ZMod (m * L))).val = Y.1.val * L + p.1.val := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt h1lt]
  have hv2 : (((Y.2.val * L + p.2.val : ℕ) : ZMod (m * L))).val = Y.2.val * L + p.2.val := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt h2lt]
  have hdim_eq : torusDim (m * L) L N = torusDim m L (N + 1) := by
    rw [torusDim_eq_mul_pow, torusDim_eq_mul_pow, pow_succ', mul_assoc]
  have h1big : (Y.1.val * L + p.1.val) * L ^ N + r1.val < torusDim (m * L) L N := by
    rw [torusDim_eq_mul_pow]
    have hstep : (Y.1.val * L + p.1.val + 1) * L ^ N ≤ (m * L) * L ^ N :=
      Nat.mul_le_mul_right _ h1lt
    linarith [r1.isLt]
  have h2big : (Y.2.val * L + p.2.val) * L ^ N + r2.val < torusDim (m * L) L N := by
    rw [torusDim_eq_mul_pow]
    have hstep : (Y.2.val * L + p.2.val + 1) * L ^ N ≤ (m * L) * L ^ N :=
      Nat.mul_le_mul_right _ h2lt
    linarith [r2.isLt]
  unfold readTorusAncestralBlock readAncestralSubBlock
  simp only [torusBlockEquiv, Equiv.coe_fn_mk]
  rw [hv1, hv2]
  have hz1 : (((((Y.1.val * L + p.1.val) * L ^ N + r1.val : ℕ) : ZMod (torusDim (m * L) L N))).val : ℕ) =
      Y.1.val * L ^ (N + 1) + (p.1.val * L ^ N + r1.val) := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt h1big, pow_succ']
    ring
  have hz2 : (((((Y.2.val * L + p.2.val) * L ^ N + r2.val : ℕ) : ZMod (torusDim (m * L) L N))).val : ℕ) =
      Y.2.val * L ^ (N + 1) + (p.2.val * L ^ N + r2.val) := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt h2big, pow_succ']
    ring
  rw [hz1, hz2]

/-! ### 3. Exact Factorization of `iterateBlockKernelsTraj` into Product of `ancestralBlockKernel` -/

/-- Exact cast equivalence between `TorusConfig M a` and `TorusConfig M b` when `a = b`. -/
def torusConfigEquiv {M : PCMGroupRep} {a b : ℕ} (h : a = b) :
    TorusConfig M a ≃ᵐ TorusConfig M b := by
  subst h; exact MeasurableEquiv.refl _

/-- Associativity re-bracketing of `iterateBlockKernelsTraj`: peeling off the OUTERMOST
(last-applied) step `oneStep m (bRev 0)` from the left. -/
public lemma iterateBlockKernelsTraj_succ_outer {M : PCMGroupRep} (L : ℕ) [NeZero L]
    (oneStep : ∀ (m : ℕ) [NeZero m], ℝ → Kernel (TorusConfig M (m * L)) (TorusConfig M m))
    [∀ (m : ℕ) [NeZero m] (b : ℝ), IsMarkovKernel (oneStep m b)]
    (m : ℕ) [NeZero m] (bRev : ℕ → ℝ) :
    ∀ (N : ℕ) (V : TorusConfig M (torusDim m L (N + 1))),
      iterateBlockKernelsTraj L oneStep m bRev (N + 1) V =
        (iterateBlockKernelsTraj L oneStep (m * L) (fun r => bRev (r + 1)) N
          (torusConfigEquiv (by rw [torusDim_eq_mul_pow, torusDim_eq_mul_pow, pow_succ', mul_assoc]) V)).bind
          (oneStep m (bRev 0)) := by
  intro N
  induction N with
  | zero =>
    intro V
    dsimp only [torusDim] at V ⊢
    change (Kernel.id ∘ₖ oneStep m (bRev 0)) V =
      (Kernel.id (torusConfigEquiv rfl V)).bind (oneStep m (bRev 0))
    rw [Kernel.id_comp, Kernel.id_apply]
    change oneStep m (bRev 0) V = (Measure.dirac V).bind (oneStep m (bRev 0))
    rw [Measure.dirac_bind (oneStep m (bRev 0)).measurable]
  | succ N ih =>
    change ∀ V : TorusConfig M (torusDim m L (N + 1) * L),
      (iterateBlockKernelsTraj L oneStep m bRev (N + 1) ∘ₖ
          oneStep (torusDim m L (N + 1)) (bRev (N + 1))) V =
        ((iterateBlockKernelsTraj L oneStep (m * L) (fun r => bRev (r + 1)) N ∘ₖ
            oneStep (torusDim (m * L) L N) (bRev (N + 1)))
          (torusConfigEquiv (by rw [torusDim_eq_mul_pow, torusDim_eq_mul_pow]; ring) V)).bind
          (oneStep m (bRev 0))
    intro V
    rw [Kernel.comp_apply, Kernel.comp_apply]
    have hcast_eq : torusDim m L (N + 1) = torusDim (m * L) L N := by
      rw [torusDim_eq_mul_pow, torusDim_eq_mul_pow, pow_succ', mul_assoc]
    have hcast_eq2 : torusDim m L (N + 1) * L = torusDim (m * L) L N * L :=
      congrArg (· * L) hcast_eq
    have hfun_eq : (⇑(iterateBlockKernelsTraj L oneStep m bRev (N + 1))) =
        (fun W => (iterateBlockKernelsTraj L oneStep (m * L) (fun r => bRev (r + 1)) N
          (torusConfigEquiv hcast_eq W)).bind (oneStep m (bRev 0))) :=
      funext ih
    rw [hfun_eq]
    have hassoc := Measure.bind_bind
      (m := oneStep (torusDim m L (N + 1)) (bRev (N + 1)) V)
      (f := fun W => iterateBlockKernelsTraj L oneStep (m * L) (fun r => bRev (r + 1)) N
        (torusConfigEquiv hcast_eq W))
      (g := oneStep m (bRev 0))
      ((iterateBlockKernelsTraj L oneStep (m * L) (fun r => bRev (r + 1)) N).measurable.comp
        (torusConfigEquiv hcast_eq).measurable).aemeasurable
      (oneStep m (bRev 0)).measurable.aemeasurable
    rw [← hassoc]
    congr 1
    have hgen : ∀ (a b : ℕ) [NeZero a] [NeZero b] (hab : a = b) (U : TorusConfig M (a * L))
        (K : Kernel (TorusConfig M b) (TorusConfig M (m * L))),
        (oneStep a (bRev (N + 1)) U).bind (fun W => K (torusConfigEquiv hab W)) =
        (oneStep b (bRev (N + 1))
          (torusConfigEquiv (congrArg (· * L) hab) U)).bind K := by
      intro a b _ _ hab U K
      subst hab
      rfl
    exact hgen (torusDim m L (N + 1)) (torusDim (m * L) L N) hcast_eq V
      (iterateBlockKernelsTraj L oneStep (m * L) (fun r => bRev (r + 1)) N)

/-- Exact product factorization of `N`-step iterated `oneStepTorusObsKernel`:
for EVERY `m ≥ 1`, `bSeq : ℕ → ℝ`, `N : ℕ`, and `V : TorusConfig M (torusDim m L N)`,
the `N`-step torus block kernel equals `Measure.pi` over `Y : TorusSite m` of
`ancestralBlockKernel ... bSeq N (readTorusAncestralBlock m L N Y V)`! -/
public theorem iterateBlockKernelsTraj_eq_pi_ancestral
    (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L)
    (hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)))
    (bSeq : ℕ → ℝ) :
    ∀ (N : ℕ) (m : ℕ) [NeZero m] (V : TorusConfig M (torusDim m L N)),
      iterateBlockKernelsTraj L (oneStepTorusObsKernel M spec hproj_meas) m
          (fun r => bSeq (N - 1 - r)) N V =
        Measure.pi (fun Y : TorusSite m =>
          ancestralBlockKernel M spec hproj_meas bSeq N
            (readTorusAncestralBlock m L N Y V)) := by
  intro N
  induction N with
  | zero =>
    intro m _ V
    dsimp only [torusDim] at V ⊢
    change Kernel.id V =
      Measure.pi (fun Y : TorusSite m =>
        Kernel.deterministic
          (fun cfg : AncestralSite L 0 → M.G => cfg (⟨0, by simp⟩, ⟨0, by simp⟩))
          (measurable_pi_apply _)
          (readTorusAncestralBlock m L 0 Y V))
    rw [Kernel.id_apply]
    simp only [Kernel.deterministic_apply]
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
    by_cases h : V ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem h]
      symm
      refine Finset.prod_eq_one fun Y _ => ?_
      have hY : V Y ∈ s Y := h Y (Set.mem_univ Y)
      have hread : readTorusAncestralBlock m L 0 Y V (⟨0, by simp⟩, ⟨0, by simp⟩) = V Y := by
        unfold readTorusAncestralBlock
        dsimp only [torusDim]
        simp only [pow_zero, mul_one, add_zero]
        congr 1; ext <;> exact ZMod.natCast_zmod_val _
      rw [hread, Measure.dirac_apply' _ (hs Y), Set.indicator_of_mem hY]
      rfl
    · rw [Set.indicator_of_notMem h]
      simp only [Set.mem_univ_pi, not_forall] at h
      rcases h with ⟨Y₀, hY₀⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ Y₀) ?_
      have hread : readTorusAncestralBlock m L 0 Y₀ V (⟨0, by simp⟩, ⟨0, by simp⟩) = V Y₀ := by
        unfold readTorusAncestralBlock
        dsimp only [torusDim]
        simp only [pow_zero, mul_one, add_zero]
        congr 1; ext <;> exact ZMod.natCast_zmod_val _
      rw [hread, Measure.dirac_apply' _ (hs Y₀), Set.indicator_of_notMem hY₀]
  | succ N ih =>
    intro m _ V
    rw [iterateBlockKernelsTraj_succ_outer]
    have hb0 : (N + 1) - 1 - 0 = N := by omega
    have hbshift : (fun r => bSeq (N + 1 - 1 - (r + 1))) = (fun r => bSeq (N - 1 - r)) := by
      funext r; congr 1; omega
    rw [hb0, hbshift]
    let Vcast : TorusConfig M (torusDim (m * L) L N) :=
      torusConfigEquiv (by rw [torusDim_eq_mul_pow, torusDim_eq_mul_pow, pow_succ', mul_assoc]) V
    rw [ih (m * L) Vcast]
    -- Apply `measure_pi_bind_disjoint` with `torusBlockEquiv m L`!
    have hdisj := measure_pi_bind_disjoint
      (e := torusBlockEquiv m L)
      (μ := fun Z : TorusSite (m * L) =>
        ancestralBlockKernel M spec hproj_meas bSeq N
          (readTorusAncestralBlock (m * L) L N Z Vcast))
      (K := fun _ : TorusSite m => singleBlockObsKernel M spec hproj_meas (bSeq N))
    have hker_eq :
        (fun w : TorusConfig M (m * L) =>
          Measure.pi (fun Y : TorusSite m =>
            singleBlockObsKernel M spec hproj_meas (bSeq N)
              (fun p : Fin L × Fin L => w (torusBlockEquiv m L ⟨Y, p⟩)))) =
        (oneStepTorusObsKernel M spec hproj_meas m (bSeq N)) := by
      funext w
      rfl
    rw [← hker_eq, hdisj]
    congr 1
    funext Y
    -- Show the `Y`-th marginal matches `ancestralBlockKernel ... (N + 1)`
    conv_rhs =>
      unfold ancestralBlockKernel ancestralBlockKernelPair
      dsimp only
      rw [Kernel.comp_apply]
    congr 1
    change Measure.pi (fun p : Fin L × Fin L =>
        ancestralBlockKernel M spec hproj_meas bSeq N
          (readTorusAncestralBlock (m * L) L N (torusBlockEquiv m L ⟨Y, p⟩) Vcast)) =
      Measure.pi (fun p : Fin L × Fin L =>
        ancestralBlockKernel M spec hproj_meas bSeq N
          (readAncestralSubBlock L N p (readTorusAncestralBlock m L (N + 1) Y V)))
    congr 1
    funext p
    congr 1
    -- Verify `readTorusAncestralBlock (m * L) L N (torusBlockEquiv m L ⟨Y, p⟩) Vcast = readAncestralSubBlock L N p (readTorusAncestralBlock m L (N + 1) Y V)`
    have hcast_apply : ∀ Z : TorusSite (torusDim (m * L) L N),
        Vcast Z = V ((Z.1.val : ℕ), (Z.2.val : ℕ)) := by
      intro Z
      have hdim_eq : torusDim m L (N + 1) = torusDim (m * L) L N := by
        rw [torusDim_eq_mul_pow, torusDim_eq_mul_pow, pow_succ', mul_assoc]
      have hgen : ∀ (a b : ℕ) [NeZero a] [NeZero b] (hab : a = b) (U : TorusConfig M a)
          (z : TorusSite b),
          torusConfigEquiv hab U z = U ((z.1.val : ℕ), (z.2.val : ℕ)) := by
        intro a b _ _ hab U z
        subst hab
        simp [torusConfigEquiv]
      exact hgen (torusDim m L (N + 1)) (torusDim (m * L) L N) hdim_eq V Z
    have hfun : Vcast = fun Z => V ((Z.1.val : ℕ), (Z.2.val : ℕ)) := funext hcast_apply
    rw [hfun]
    exact readTorusBlock_readTorusAncestralBlock_step m L N Y p V

/-! ### 4. Concrete `iterated_block_edge_marginal` for Translation-Invariant States (§5.1, §5.3) -/

private lemma readTorusAncestralBlock_restrictToTorus
    (M : PCMGroupRep) (m L : ℕ) [NeZero m] [NeZero L]
    (N : ℕ) (Y : TorusSite m) (ω : LatticeConfig M.G) :
    readTorusAncestralBlock m L N Y (restrictToTorus M (torusDim m L N) ω) =
      readAncestralBlock L N ((Y.1.val * L ^ N : ℕ) : ℤ) ((Y.2.val * L ^ N : ℕ) : ℤ) ω := by
  funext ⟨r1, r2⟩
  unfold readTorusAncestralBlock restrictToTorus readAncestralBlock
  have h1lt : Y.1.val * L ^ N + r1.val < torusDim m L N := by
    rw [torusDim_eq_mul_pow]
    have hY1 : Y.1.val + 1 ≤ m := Y.1.val_lt
    have hmul : (Y.1.val + 1) * L ^ N ≤ m * L ^ N := Nat.mul_le_mul_right _ hY1
    linarith [r1.isLt]
  have h2lt : Y.2.val * L ^ N + r2.val < torusDim m L N := by
    rw [torusDim_eq_mul_pow]
    have hY2 : Y.2.val + 1 ≤ m := Y.2.val_lt
    have hmul : (Y.2.val + 1) * L ^ N ≤ m * L ^ N := Nat.mul_le_mul_right _ hY2
    linarith [r2.isLt]
  have hv1 : (((Y.1.val * L ^ N + r1.val : ℕ) : ZMod (torusDim m L N))).val =
      Y.1.val * L ^ N + r1.val := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt h1lt]
  have hv2 : (((Y.2.val * L ^ N + r2.val : ℕ) : ZMod (torusDim m L N))).val =
      Y.2.val * L ^ N + r2.val := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt h2lt]
  rw [hv1, hv2]
  push_cast
  rfl

/-- Concrete proof of `BlockClosureExternalInputs.iterated_block_edge_marginal` for the
actual Section 3 two-branch torus block kernel `oneStepTorusObsKernel` and `N`-step
`ancestralBlockKernel`, valid for every translation-invariant probability measure `μ`,
every running coupling sequence `bSeq : ℕ → ℝ`, and both coordinate directions. -/
public theorem iterated_block_edge_marginal_concrete
    (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L)
    (hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)))
    (m : ℕ) [NeZero m] (bSeq : ℕ → ℝ) (N : ℕ)
    (μ : Measure (LatticeConfig M.G)) [IsProbabilityMeasure μ]
    (dir : CoordDir) (htrans : IsTranslationInvariant M μ)
    (x : TorusSite m)
    (hnowrap : match dir with
      | .time => x.1.val + 1 < m
      | .space => x.2.val + 1 < m)
    (φ : M.G → M.G → ℝ) (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_bdd : ∃ C, ∀ u v, |φ u v| ≤ C) :
    let step := match dir with | .time => stepX m | .space => stepY m
    let ox : ℤ := match dir with | .time => (L ^ N : ℤ) | .space => 0
    let oy : ℤ := match dir with | .time => 0 | .space => (L ^ N : ℤ)
    (∫ V, φ (V x) (V (x + step)) ∂(
        (squareMarginal M (torusDim m L N) μ).bind
          (iterateBlockKernelsTraj L (oneStepTorusObsKernel M spec hproj_meas) m
            (fun r => bSeq (N - 1 - r)) N))) =
    ∫ ω, (∫ u, ∫ v, φ u v
      ∂(ancestralBlockKernel M spec hproj_meas bSeq N (readAncestralBlock L N ox oy ω))
      ∂(ancestralBlockKernel M spec hproj_meas bSeq N (readAncestralBlock L N 0 0 ω))) ∂μ := by
  intro step ox oy
  let K_tot := iterateBlockKernelsTraj L (oneStepTorusObsKernel M spec hproj_meas) m
    (fun r => bSeq (N - 1 - r)) N
  have : IsMarkovKernel K_tot := inferInstance
  rcases hφ_bdd with ⟨C, hC⟩
  have hmeas_φ_pair : Measurable (fun V : TorusConfig M m => φ (V x) (V (x + step))) := by
    change Measurable (Function.uncurry φ ∘ fun V : TorusConfig M m => (V x, V (x + step)))
    exact hφ_meas.comp ((measurable_pi_apply x).prodMk (measurable_pi_apply (x + step)))
  have hmeas_rest : Measurable (restrictToTorus M (torusDim m L N)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have : IsProbabilityMeasure (squareMarginal M (torusDim m L N) μ) := by
    unfold squareMarginal
    exact ⟨by rw [Measure.map_apply hmeas_rest MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hint_bind : Integrable (fun V : TorusConfig M m => φ (V x) (V (x + step)))
      ((squareMarginal M (torusDim m L N) μ).bind K_tot) := by
    have : IsProbabilityMeasure ((squareMarginal M (torusDim m L N) μ).bind K_tot) := by
      constructor
      rw [Measure.bind_apply MeasurableSet.univ K_tot.measurable.aemeasurable]
      simp only [measure_univ, lintegral_const, one_mul]
    exact (integrable_const C).mono' hmeas_φ_pair.aestronglyMeasurable
      (Filter.Eventually.of_forall fun V => by simpa [Real.norm_eq_abs] using hC (V x) (V (x + step)))
  have hstep_ne : x ≠ x + step := by
    cases dir with
    | time =>
      intro heq
      have h1 := congrArg Prod.fst heq
      dsimp only [step, stepX] at h1
      have : Fact (1 < m) := ⟨by omega⟩
      have hne1 : (1 : ZMod m) ≠ 0 := by
        intro h0
        have hval := congrArg ZMod.val h0
        rw [ZMod.val_one, ZMod.val_zero] at hval
        omega
      have : (1 : ZMod m) = 0 := by
        have hsub := congrArg (fun z : ZMod m => z - x.1) h1
        simpa using hsub.symm
      exact hne1 this
    | space =>
      intro heq
      have h2 := congrArg Prod.snd heq
      dsimp only [step, stepY] at h2
      have : Fact (1 < m) := ⟨by omega⟩
      have hne1 : (1 : ZMod m) ≠ 0 := by
        intro h0
        have hval := congrArg ZMod.val h0
        rw [ZMod.val_one, ZMod.val_zero] at hval
        omega
      have : (1 : ZMod m) = 0 := by
        have hsub := congrArg (fun z : ZMod m => z - x.2) h2
        simpa using hsub.symm
      exact hne1 this
  -- Expand `(squareMarginal ... μ).bind K_tot` via `ProbabilityTheory.integral_comp`
  have hbind_eq :
      (∫ V, φ (V x) (V (x + step)) ∂((squareMarginal M (torusDim m L N) μ).bind K_tot)) =
      ∫ W, (∫ V, φ (V x) (V (x + step)) ∂(K_tot W)) ∂(squareMarginal M (torusDim m L N) μ) := by
    let κ0 : Kernel Unit (TorusConfig M (torusDim m L N)) :=
      Kernel.const Unit (squareMarginal M (torusDim m L N) μ)
    have hcomp_eq : (K_tot ∘ₖ κ0) () = (squareMarginal M (torusDim m L N) μ).bind K_tot := by
      rw [Kernel.comp_apply]; rfl
    have hint_c : Integrable (fun V : TorusConfig M m => φ (V x) (V (x + step))) ((K_tot ∘ₖ κ0) ()) := by
      rwa [hcomp_eq]
    have h := ProbabilityTheory.Kernel.integral_comp hint_c
    rw [hcomp_eq] at h
    simpa [κ0] using h
  rw [hbind_eq]
  have hinner_eq : ∀ W : TorusConfig M (torusDim m L N),
      (∫ V, φ (V x) (V (x + step)) ∂(K_tot W)) =
        ∫ u, ∫ v, φ u v
          ∂(ancestralBlockKernel M spec hproj_meas bSeq N (readTorusAncestralBlock m L N (x + step) W))
          ∂(ancestralBlockKernel M spec hproj_meas bSeq N (readTorusAncestralBlock m L N x W)) := by
    intro W
    change (∫ V, φ (V x) (V (x + step)) ∂(iterateBlockKernelsTraj L
        (oneStepTorusObsKernel M spec hproj_meas) m (fun r => bSeq (N - 1 - r)) N W)) = _
    rw [iterateBlockKernelsTraj_eq_pi_ancestral]
    exact integral_pi_two_coords _ hstep_ne φ hφ_meas ⟨C, hC⟩
  simp_rw [hinner_eq]
  have hmeas_outer : Measurable (fun W : TorusConfig M (torusDim m L N) =>
      ∫ u, ∫ v, φ u v
        ∂(ancestralBlockKernel M spec hproj_meas bSeq N (readTorusAncestralBlock m L N (x + step) W))
        ∂(ancestralBlockKernel M spec hproj_meas bSeq N (readTorusAncestralBlock m L N x W))) := by
    have h1 : (fun W : TorusConfig M (torusDim m L N) =>
        ∫ u, ∫ v, φ u v
          ∂(ancestralBlockKernel M spec hproj_meas bSeq N (readTorusAncestralBlock m L N (x + step) W))
          ∂(ancestralBlockKernel M spec hproj_meas bSeq N (readTorusAncestralBlock m L N x W))) =
        (fun W => ∫ V, φ (V x) (V (x + step)) ∂(K_tot W)) :=
      funext fun W => (hinner_eq W).symm
    rw [h1]
    exact (hmeas_φ_pair.stronglyMeasurable.integral_kernel (κ := K_tot)).measurable
  unfold squareMarginal
  rw [integral_map hmeas_rest.aemeasurable hmeas_outer.aestronglyMeasurable]
  simp_rw [readTorusAncestralBlock_restrictToTorus]
  -- Shift `ω` by `(x.1.val * L^N, x.2.val * L^N)` using `IsTranslationInvariant M μ`!
  let dx : ℤ := (x.1.val * L ^ N : ℕ)
  let dy : ℤ := (x.2.val * L ^ N : ℕ)
  have hshift_x : ∀ ω : LatticeConfig M.G,
      readAncestralBlock L N dx dy ω = readAncestralBlock L N 0 0 (shiftLattice dx dy ω) := by
    intro ω; funext p; unfold readAncestralBlock shiftLattice
    congr 1; ext <;> simp [add_comm]
  have hshift_y : ∀ ω : LatticeConfig M.G,
      readAncestralBlock L N (((x + step).1.val * L ^ N : ℕ) : ℤ)
        (((x + step).2.val * L ^ N : ℕ) : ℤ) ω =
      readAncestralBlock L N ox oy (shiftLattice dx dy ω) := by
    intro ω; funext p; unfold readAncestralBlock shiftLattice
    cases dir with
    | time =>
      dsimp only [step, stepX, ox, oy, dx, dy] at hnowrap ⊢
      have hv1 : (x.1 + 1).val = x.1.val + 1 := by
        have h1 : (x.1 + 1 : ZMod m) = ((x.1.val + 1 : ℕ) : ZMod m) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt hnowrap]
      have hv2 : (x.2 + 0).val = x.2.val := by rw [add_zero]
      have hpair1 : (x + (1, 0)).1 = x.1 + 1 := rfl
      have hpair2 : (x + (1, 0)).2 = x.2 + 0 := rfl
      rw [hpair1, hpair2, hv1, hv2]
      congr 1; ext <;> (push_cast; ring)
    | space =>
      dsimp only [step, stepY, ox, oy, dx, dy] at hnowrap ⊢
      have hv1 : (x.1 + 0).val = x.1.val := by rw [add_zero]
      have hv2 : (x.2 + 1).val = x.2.val + 1 := by
        have h2 : (x.2 + 1 : ZMod m) = ((x.2.val + 1 : ℕ) : ZMod m) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        rw [h2, ZMod.val_natCast, Nat.mod_eq_of_lt hnowrap]
      have hpair1 : (x + (0, 1)).1 = x.1 + 0 := rfl
      have hpair2 : (x + (0, 1)).2 = x.2 + 1 := rfl
      rw [hpair1, hpair2, hv1, hv2]
      congr 1; ext <;> (push_cast; ring)
  have hshift_eq :
      (∫ ω, (∫ u, ∫ v, φ u v
        ∂(ancestralBlockKernel M spec hproj_meas bSeq N
          (readAncestralBlock L N (((x + step).1.val * L ^ N : ℕ) : ℤ)
            (((x + step).2.val * L ^ N : ℕ) : ℤ) ω))
        ∂(ancestralBlockKernel M spec hproj_meas bSeq N
          (readAncestralBlock L N dx dy ω))) ∂μ) =
      ∫ ω, (∫ u, ∫ v, φ u v
        ∂(ancestralBlockKernel M spec hproj_meas bSeq N
          (readAncestralBlock L N ox oy (shiftLattice dx dy ω)))
        ∂(ancestralBlockKernel M spec hproj_meas bSeq N
          (readAncestralBlock L N 0 0 (shiftLattice dx dy ω)))) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω => by dsimp only; rw [hshift_x ω, hshift_y ω])
  rw [hshift_eq]
  have hmeas_shift : Measurable (shiftLattice (G := M.G) dx dy) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hmeas_rhs : Measurable (fun ω : LatticeConfig M.G =>
      ∫ u, ∫ v, φ u v
        ∂(ancestralBlockKernel M spec hproj_meas bSeq N (readAncestralBlock L N ox oy ω))
        ∂(ancestralBlockKernel M spec hproj_meas bSeq N (readAncestralBlock L N 0 0 ω))) := by
    have hm0 : Measurable (readAncestralBlock (G := M.G) L N 0 0) :=
      Measurable.of_eval fun _ => measurable_pi_apply _
    have hm1 : Measurable (readAncestralBlock (G := M.G) L N ox oy) :=
      Measurable.of_eval fun _ => measurable_pi_apply _
    let κ_prod : Kernel (LatticeConfig M.G) (M.G × M.G) :=
      (ancestralBlockKernel M spec hproj_meas bSeq N).comap _ hm0 ×ₖ
        (ancestralBlockKernel M spec hproj_meas bSeq N).comap _ hm1
    have hrew_prod : (fun ω : LatticeConfig M.G =>
        ∫ u, ∫ v, φ u v
          ∂(ancestralBlockKernel M spec hproj_meas bSeq N (readAncestralBlock L N ox oy ω))
          ∂(ancestralBlockKernel M spec hproj_meas bSeq N (readAncestralBlock L N 0 0 ω))) =
        (fun ω => ∫ p : M.G × M.G, Function.uncurry φ p ∂(κ_prod ω)) := by
      funext ω
      have hκ_eq : κ_prod ω =
          (ancestralBlockKernel M spec hproj_meas bSeq N (readAncestralBlock L N 0 0 ω)).prod
            (ancestralBlockKernel M spec hproj_meas bSeq N (readAncestralBlock L N ox oy ω)) := by
        simp [κ_prod, Kernel.prod_apply]
      rw [hκ_eq]
      have hint_p : Integrable (Function.uncurry φ)
          ((ancestralBlockKernel M spec hproj_meas bSeq N (readAncestralBlock L N 0 0 ω)).prod
            (ancestralBlockKernel M spec hproj_meas bSeq N (readAncestralBlock L N ox oy ω))) :=
        (integrable_const C).mono' hφ_meas.aestronglyMeasurable
          (Filter.Eventually.of_forall fun p => by
            simpa [Real.norm_eq_abs, Function.uncurry] using hC p.1 p.2)
      exact (integral_prod (Function.uncurry φ) hint_p).symm
    rw [hrew_prod]
    exact (hφ_meas.stronglyMeasurable.integral_kernel (κ := κ_prod)).measurable
  have hmap_eq := integral_map (μ := μ) hmeas_shift.aemeasurable hmeas_rhs.aestronglyMeasurable
  rw [htrans dx dy] at hmap_eq
  exact hmap_eq.symm

end PCMMassGap
