-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Proofs.TorusDrift
public import PCMMassGap.Proofs.TorusZMatchingBridge
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.2 Fixed-Period Contraction-Length Winding Decay & Unnormalized Matching

Pure Lean deductions for fixed-period matching (`v1.tex:1436–1534`, keeping unnormalized
Gaussian/volume prefactors and using actual lifted contraction path length `≥ c · u` with
`u = m L^j`, completely independent of running support scales `ℳ_{j-1}`):
1. **Covering-space lifted contraction-path length lower bounds (`v1.tex:1506–1518`):**
   - `winding_path_length_ge_period`: any closed loop in `(ℤ / u ℤ)²` lifted to a path
     `p : Fin (k + 1) → ℤ²` with distinct endpoints `p 0 ≠ p k` has `ℓ¹` path length `≥ u`.
   - `non_minimal_lift_dist_ge_half_period`: any two distinct lifts `y₁ ≠ y₂` projecting to
     the same torus site satisfy `d₁(y₁, y₂) ≥ u`, so for any anchor `x` at least one has
     `d₁(x, y_i) ≥ u / 2`.
   - `winding_tail_exp_decay`: for any finite sum of exponentially weighted paths/kernels
     `∑ K(y) * exp(c * len y) ≤ C₀`, the tail with `len y ≥ c₀ * u` is bounded by
     `C₀ * exp(-c * c₀ * u)` (pure exponential decay in `u = m L^j`, zero `ℳ_{j-1}` dependence).
2. **Exact unnormalized Gaussian & cumulant algebra (`v1.tex:1471–1505`):**
   - `unnormalized_log_shift_asymp`: exact `β⁻¹` coefficient
     `lim_{β → ∞} β * (log (β + B_s) - log β) = B_s`.
   - `doubling_unnormalized_gaussian_exact`: volume-proportional bulk terms `v * m'²` cancel
     identically under `4 f(m) - f(2 m)`, while the unnormalized pinned last-layer Gaussian
     shift `-((d * (m'² - 1)) / 2) * B_s` yields EXACTLY `+(3 * d / 2) * B_s`.
3. **Finite-depth winding propagation & `DriftExternalInputs` assembly (`v1.tex:1515–1534`):**
   - `finite_depth_winding_sum_le_tsum`: finite `s`-layer propagated winding sum is uniformly
     bounded by the convergent infinite series of `TorusDrift.doubling_cancellation_and_winding_sum_proof`.
   - `mkDriftExternalInputsOfLayerMatching`: builds a concrete `DriftExternalInputs M B PT`
     from fixed-period unnormalized matching at `m' ∈ {m, 2 m}` + uniform Green bound `CG`
     (linking directly to `PinnedTorusApplication.exists_pinnedTorusSystem_with_green_asymp` and
     `TorusZMatchingBridge.torusZ_eq_pinnedTorusZ`).
   - `torusZ_doubling_matching_bound`: exact uniform-in-`s` drift comparison for the unpinned
     torus partition function `torusZ M (m * B.L ^ s) β` vs `torusZ M (2 * m * B.L ^ s) β`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators

/-! ### 1. Covering-Space Lifted Contraction-Path Length Lower Bounds (`v1.tex:1506–1518`) -/

/-- `ℓ¹` lattice distance on `ℤ²`. -/
def latticeL1Dist (x y : LatticeSite) : ℤ :=
  |x.1 - y.1| + |x.2 - y.2|

/-- Canonical covering projection `ℤ² → (ℤ / u ℤ)² = TorusSite u`. -/
def torusCoverProj (u : ℕ) (x : LatticeSite) : TorusSite u :=
  ((x.1 : ZMod u), (x.2 : ZMod u))

/-- Total `ℓ¹` length of a finite lattice path `p : Fin (k + 1) → ℤ²`. -/
def latticePathLen {k : ℕ} (p : Fin (k + 1) → LatticeSite) : ℤ :=
  ∑ i : Fin k, latticeL1Dist (p i.castSucc) (p i.succ)

public lemma latticeL1Dist_nonneg (x y : LatticeSite) : 0 ≤ latticeL1Dist x y := by
  unfold latticeL1Dist; positivity

public lemma latticeL1Dist_triangle (x y z : LatticeSite) :
    latticeL1Dist x z ≤ latticeL1Dist x y + latticeL1Dist y z := by
  unfold latticeL1Dist
  have h1 := abs_sub_le x.1 y.1 z.1
  have h2 := abs_sub_le x.2 y.2 z.2
  linarith

public lemma latticeL1Dist_le_pathLen {k : ℕ} (p : Fin (k + 1) → LatticeSite) :
    latticeL1Dist (p 0) (p (Fin.last k)) ≤ latticePathLen p := by
  induction k with
  | zero =>
    unfold latticePathLen latticeL1Dist
    simp
  | succ m ih =>
    let q : Fin (m + 1) → LatticeSite := fun i => p i.castSucc
    have hq := ih q
    have hlast : q (Fin.last m) = p (Fin.last m).castSucc := rfl
    have h0 : q 0 = p 0 := rfl
    have hstep : latticePathLen p =
        latticePathLen q + latticeL1Dist (p (Fin.last m).castSucc) (p (Fin.last (m + 1))) := by
      unfold latticePathLen
      rw [Fin.sum_univ_castSucc]
      rfl
    rw [h0, hlast] at hq
    rw [hstep]
    exact (latticeL1Dist_triangle (p 0) (p (Fin.last m).castSucc) (p (Fin.last (m + 1)))).trans
      (by linarith)

/-- Any two distinct lifts `x ≠ y ∈ ℤ²` projecting to the same site on `(ℤ / u ℤ)²` (`u ≥ 1`)
have `ℓ¹` distance at least `u`. -/
public theorem distinct_lifts_dist_ge_period {u : ℕ} (hu : 1 ≤ u) {x y : LatticeSite}
    (hproj : torusCoverProj u x = torusCoverProj u y) (hne : x ≠ y) :
    (u : ℤ) ≤ latticeL1Dist x y := by
  have h1 : ((x.1 : ZMod u) = (y.1 : ZMod u)) := congrArg Prod.fst hproj
  have h2 : ((x.2 : ZMod u) = (y.2 : ZMod u)) := congrArg Prod.snd hproj
  have hdvd1 : (u : ℤ) ∣ (x.1 - y.1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h1, sub_self]
  have hdvd2 : (u : ℤ) ∣ (x.2 - y.2) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h2, sub_self]
  have hu_pos : (0 : ℤ) < (u : ℤ) := by exact_mod_cast (show 0 < u by omega)
  unfold latticeL1Dist
  by_cases hx1 : x.1 = y.1
  · have hx2 : x.2 ≠ y.2 := fun h => hne (Prod.ext hx1 h)
    have hne0 : x.2 - y.2 ≠ 0 := sub_ne_zero.mpr hx2
    have hge : (u : ℤ) ≤ |x.2 - y.2| := by
      rcases hdvd2 with ⟨q, hq⟩
      have hq0 : q ≠ 0 := fun h => hne0 (by rw [hq, h, mul_zero])
      have hqabs : 1 ≤ |q| := Int.one_le_abs hq0
      rw [hq, abs_mul, abs_of_pos hu_pos]
      nlinarith
    linarith [abs_nonneg (x.1 - y.1)]
  · have hne0 : x.1 - y.1 ≠ 0 := sub_ne_zero.mpr hx1
    have hge : (u : ℤ) ≤ |x.1 - y.1| := by
      rcases hdvd1 with ⟨q, hq⟩
      have hq0 : q ≠ 0 := fun h => hne0 (by rw [hq, h, mul_zero])
      have hqabs : 1 ≤ |q| := Int.one_le_abs hq0
      rw [hq, abs_mul, abs_of_pos hu_pos]
      nlinarith
    linarith [abs_nonneg (x.2 - y.2)]

/-- Covering-space lifted contraction-path length lower bound (`v1.tex:1506–1512`):
any finite lattice path `p : Fin (k + 1) → ℤ²` whose endpoints project to the same torus site
on `(ℤ / u ℤ)²` (`u ≥ 1`) yet are distinct in `ℤ²` has total `ℓ¹` path length `≥ u`
(independent of any running support scale `ℳ_{j-1}`). -/
public theorem winding_path_length_ge_period {u k : ℕ} (hu : 1 ≤ u)
    (p : Fin (k + 1) → LatticeSite)
    (hclosed : torusCoverProj u (p 0) = torusCoverProj u (p (Fin.last k)))
    (hwind : p 0 ≠ p (Fin.last k)) :
    (u : ℤ) ≤ latticePathLen p :=
  (distinct_lifts_dist_ge_period hu hclosed hwind).trans (latticeL1Dist_le_pathLen p)

/-- Non-minimal lift distance lower bound: for any anchor `x` and two distinct lifts `y₁ ≠ y₂`
of the same torus site on `(ℤ / u ℤ)²`, `(u : ℝ) / 2 ≤ max (d₁(x, y₁)) (d₁(x, y₂))`. -/
public theorem non_minimal_lift_dist_ge_half_period {u : ℕ} (hu : 1 ≤ u)
    (x y₁ y₂ : LatticeSite) (hproj : torusCoverProj u y₁ = torusCoverProj u y₂) (hne : y₁ ≠ y₂) :
    (u : ℝ) / 2 ≤ max (latticeL1Dist x y₁ : ℝ) (latticeL1Dist x y₂ : ℝ) := by
  have h12 : (u : ℤ) ≤ latticeL1Dist y₁ y₂ := distinct_lifts_dist_ge_period hu hproj hne
  have hsymm : latticeL1Dist y₁ x = latticeL1Dist x y₁ := by
    unfold latticeL1Dist; rw [abs_sub_comm y₁.1 x.1, abs_sub_comm y₁.2 x.2]
  have htri : latticeL1Dist y₁ y₂ ≤ latticeL1Dist x y₁ + latticeL1Dist x y₂ := by
    rw [← hsymm]; exact latticeL1Dist_triangle y₁ x y₂
  have hsum_r : (u : ℝ) ≤ (latticeL1Dist x y₁ : ℝ) + (latticeL1Dist x y₂ : ℝ) := by
    exact_mod_cast h12.trans htri
  have hm1 : (latticeL1Dist x y₁ : ℝ) ≤ max (latticeL1Dist x y₁ : ℝ) (latticeL1Dist x y₂ : ℝ) :=
    le_max_left _ _
  have hm2 : (latticeL1Dist x y₂ : ℝ) ≤ max (latticeL1Dist x y₁ : ℝ) (latticeL1Dist x y₂ : ℝ) :=
    le_max_right _ _
  linarith

/-- Pure exponential winding-tail bound (`v1.tex:1508–1515`):
for any finite family `I` of weighted paths/contractions with `0 ≤ K i`, length `len i`, and
exponential moment bound `∑ i ∈ I, K i * exp(c * len i) ≤ C₀` (`c > 0`), the tail over
winding discrepancies with `c₀ * u ≤ len i` decays purely exponentially in `u`:
`∑_{c₀ * u ≤ len i} K i ≤ C₀ * exp(-c * c₀ * u)` (ZERO `ℳ_{j-1}` denominator!). -/
public theorem winding_tail_exp_decay {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (K len : ι → ℝ) (hK : ∀ i ∈ I, 0 ≤ K i)
    (c c₀ u C₀ : ℝ) (hc : 0 < c)
    (hmom : ∑ i ∈ I, K i * Real.exp (c * len i) ≤ C₀) :
    ∑ i ∈ I.filter (fun i => c₀ * u ≤ len i), K i ≤ C₀ * Real.exp (-c * c₀ * u) := by
  have hterm : ∀ i ∈ I.filter (fun i => c₀ * u ≤ len i),
      K i ≤ (K i * Real.exp (c * len i)) * Real.exp (-c * c₀ * u) := by
    intro i hi
    have hmem := Finset.mem_filter.mp hi
    have hexp_ge : 1 ≤ Real.exp (c * len i) * Real.exp (-c * c₀ * u) := by
      rw [← Real.exp_add]
      have harg : 0 ≤ c * len i + -c * c₀ * u := by nlinarith [hmem.2]
      exact Real.one_le_exp harg
    calc K i = K i * 1 := (mul_one _).symm
      _ ≤ K i * (Real.exp (c * len i) * Real.exp (-c * c₀ * u)) :=
          mul_le_mul_of_nonneg_left hexp_ge (hK i hmem.1)
      _ = (K i * Real.exp (c * len i)) * Real.exp (-c * c₀ * u) := by ring
  calc ∑ i ∈ I.filter (fun i => c₀ * u ≤ len i), K i
      ≤ ∑ i ∈ I.filter (fun i => c₀ * u ≤ len i),
          (K i * Real.exp (c * len i)) * Real.exp (-c * c₀ * u) := Finset.sum_le_sum hterm
    _ = (∑ i ∈ I.filter (fun i => c₀ * u ≤ len i), K i * Real.exp (c * len i)) *
          Real.exp (-c * c₀ * u) := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ i ∈ I, K i * Real.exp (c * len i)) * Real.exp (-c * c₀ * u) :=
        mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ I)
            (fun i hi _ => mul_nonneg (hK i hi) (Real.exp_pos _).le))
          (Real.exp_pos _).le
    _ ≤ C₀ * Real.exp (-c * c₀ * u) := mul_le_mul_of_nonneg_right hmom (Real.exp_pos _).le

/-! ### 2. Exact Unnormalized Gaussian Shift & Doubling Algebra (`v1.tex:1471–1505`) -/

/-- Exact `β⁻¹` asymptotic of the unnormalized log-coupling shift `log(β + B_s) - log β`
(`v1.tex:1501–1504`): `lim_{β → ∞} β * (log(β + B_s) - log β) = B_s`. -/
public theorem unnormalized_log_shift_asymp (B_s : ℝ) :
    ∀ ε > 0, ∃ β₀ > 0, ∀ β ≥ β₀,
      |β * (Real.log (β + B_s) - Real.log β) - B_s| < ε := by
  intro ε hε
  let β₀ : ℝ := max (2 * |B_s| + 1) ((2 * B_s ^ 2 + 1) / ε)
  have hβ₀_pos : 0 < β₀ := lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 * |B_s| + 1) (le_max_left _ _)
  refine ⟨β₀, hβ₀_pos, fun β hβ => ?_⟩
  have hβ_pos : 0 < β := lt_of_lt_of_le hβ₀_pos hβ
  have hβ_big : 2 * |B_s| + 1 ≤ β := le_trans (le_max_left _ _) hβ
  have hβ_eps : (2 * B_s ^ 2 + 1) / ε ≤ β := le_trans (le_max_right _ _) hβ
  let x : ℝ := B_s / β
  have hx_abs : |x| ≤ 1 / 2 := by
    dsimp only [x]
    rw [abs_div, abs_of_pos hβ_pos, div_le_iff₀ hβ_pos]
    linarith
  have h1px_pos : 0 < 1 + x := by
    have := (abs_le.mp hx_abs).1; linarith
  have hlog_eq : Real.log (β + B_s) - Real.log β = Real.log (1 + x) := by
    have hsum : β + B_s = β * (1 + x) := by dsimp only [x]; field_simp [hβ_pos.ne']
    rw [hsum, Real.log_mul hβ_pos.ne' h1px_pos.ne']; ring
  -- Elementary tight bracket: `x - 2 x² ≤ log(1 + x) ≤ x` for `|x| ≤ 1/2`
  have hlog_upper : Real.log (1 + x) ≤ x := by
    have := Real.log_le_sub_one_of_pos h1px_pos
    linarith
  have hlog_lower : x - 2 * x ^ 2 ≤ Real.log (1 + x) := by
    have hinv_pos : 0 < (1 + x)⁻¹ := inv_pos.mpr h1px_pos
    have h1 := Real.log_le_sub_one_of_pos hinv_pos
    rw [Real.log_inv] at h1
    have h2 : 1 - (1 + x)⁻¹ ≤ Real.log (1 + x) := by linarith
    have h3 : x - 2 * x ^ 2 ≤ 1 - (1 + x)⁻¹ := by
      have hdiff : (1 - (1 + x)⁻¹) - (x - 2 * x ^ 2) = x ^ 2 * (1 + 2 * x) / (1 + x) := by
        field_simp [h1px_pos.ne']; ring
      have h12x : 0 ≤ 1 + 2 * x := by have := (abs_le.mp hx_abs).1; linarith
      have hnn : 0 ≤ x ^ 2 * (1 + 2 * x) / (1 + x) :=
        div_nonneg (mul_nonneg (sq_nonneg x) h12x) h1px_pos.le
      linarith
    exact h3.trans h2
  rw [hlog_eq]
  have h1 : β * Real.log (1 + x) - B_s = β * (Real.log (1 + x) - x) := by
    dsimp only [x]; field_simp [hβ_pos.ne']
  rw [h1, abs_mul, abs_of_pos hβ_pos]
  have habs_le : |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
    rw [abs_le]; constructor <;> linarith [sq_nonneg x]
  have hbound : β * (2 * x ^ 2) = 2 * B_s ^ 2 / β := by dsimp only [x]; field_simp [hβ_pos.ne']
  have hlt : 2 * B_s ^ 2 / β < ε := by
    rw [div_lt_iff₀ hβ_pos]
    rw [div_le_iff₀ hε] at hβ_eps
    linarith
  calc β * |Real.log (1 + x) - x|
      ≤ β * (2 * x ^ 2) := mul_le_mul_of_nonneg_left habs_le hβ_pos.le
    _ = 2 * B_s ^ 2 / β := hbound
    _ < ε := hlt

/-- Exact unnormalized doubling identity (`v1.tex:1497–1504`):
volume-proportional bulk terms `v * m'²` cancel identically under `4 f(m) - f(2 m)`, while
the unnormalized pinned last-layer Gaussian shift `-((d * (m'² - 1)) / 2) * B_s` gives
EXACTLY `+(3 * d / 2) * B_s`. -/
public theorem doubling_unnormalized_gaussian_exact (d : ℕ) (m : ℕ) (v B_s : ℝ) :
    4 * (v * (m : ℝ) ^ 2 - ((d : ℝ) * ((m : ℝ) ^ 2 - 1) / 2) * B_s) -
      (v * ((2 * m : ℕ) : ℝ) ^ 2 - ((d : ℝ) * (((2 * m : ℕ) : ℝ) ^ 2 - 1) / 2) * B_s) =
    (3 * (d : ℝ) / 2) * B_s := by
  push_cast; ring

/-! ### 3. Finite-Depth Winding Propagation & Direct `DriftExternalInputs` Construction -/

/-- Uniform-in-depth `s` bound: the finite `s`-layer propagated winding sum at period `m'` is
bounded by the convergent infinite series of `doubling_cancellation_and_winding_sum_proof`. -/
public theorem finite_depth_winding_sum_le_tsum (m' L : ℕ) (c_wind Cw : ℝ)
    (hm' : 1 ≤ m') (hL : 2 ≤ L) (hc : 0 < c_wind) (hCw : 1 ≤ Cw) (s : ℕ) :
    ∑ j ∈ Finset.range s,
      (1 + (j : ℝ)) ^ 2 * ((m' : ℝ) * (L : ℝ) ^ j) ^ 2 * Cw ^ (j + 1) *
        Real.exp (-c_wind * (m' : ℝ) * (L : ℝ) ^ j) ≤
    ∑' j : ℕ,
      (1 + (j : ℝ)) ^ 2 * ((m' : ℝ) * (L : ℝ) ^ j) ^ 2 * Cw ^ (j + 1) *
        Real.exp (-c_wind * (m' : ℝ) * (L : ℝ) ^ j) := by
  have hsumm := (PCMMassGap.Proofs.doubling_cancellation_and_winding_sum_proof.2
    m' L c_wind Cw hm' hL hc hCw)
  have hnn : ∀ j : ℕ, 0 ≤ (1 + (j : ℝ)) ^ 2 * ((m' : ℝ) * (L : ℝ) ^ j) ^ 2 * Cw ^ (j + 1) *
      Real.exp (-c_wind * (m' : ℝ) * (L : ℝ) ^ j) := by
    intro j
    have hCw_nn : 0 ≤ Cw := by linarith
    positivity
  exact hsumm.sum_le_tsum (Finset.range s) (fun j _ => hnn j)

/-- Direct construction of `DriftExternalInputs M B PT` from:
- a fixed admitted dyadic terminal period `m ≥ 4`,
- the uniform logarithmic Green-function bound `CG` on `PT` (supplied by
  `PinnedTorusApplication.exists_pinnedTorusSystem_with_green_asymp`), and
- the fixed-period unnormalized `s`-layer matching estimate at `m' ∈ {m, 2 m}` with contraction-length
  winding decay `exp(-c_wind * m' * B.L ^ j)` (NO running scale `ℳ_{j-1}`!). -/
public def mkDriftExternalInputsOfLayerMatching (M : PCMGroupRep)
    (B : BlockClosureExternalInputs M) (PT : PinnedTorusSystem M)
    (m : ℕ) (hm : 4 ≤ m) (hm_adm : IsAdmittedPeriod m)
    (CG : ℝ) (hCG : 0 ≤ CG)
    (hgreen : ∀ (n : ℕ) [NeZero n] (hn : 4 ≤ n),
      |(PT.T_green n hn).G 0 - Real.log (n : ℝ) / (2 * Real.pi)| ≤ CG)
    (c_wind : ℝ) (hc_wind : 0 < c_wind) (Cw : ℝ) (hCw : 1 ≤ Cw)
    (v_layer : ℕ → ℝ) (Clast : ℕ → ℝ) (hClast : ∀ m', 0 ≤ Clast m')
    (hmatch_finite :
      ∀ (m' : ℕ), (m' = m ∨ m' = 2 * m) → ∀ s : ℕ,
        let n := m' * B.L ^ s
        let Bs := ∑ h ∈ Finset.range s, B.alpha h
        |PT.A_val n - (v_layer s * (m' : ℝ) ^ 2 -
            ((M.dim : ℝ) * ((m' : ℝ) ^ 2 - 1) / 2) * Bs)| ≤
          Clast m' +
            ∑ j ∈ Finset.range s,
              (1 + (j : ℝ)) ^ 2 * ((m' : ℝ) * (B.L : ℝ) ^ j) ^ 2 * Cw ^ (j + 1) *
                Real.exp (-c_wind * (m' : ℝ) * (B.L : ℝ) ^ j)) :
    DriftExternalInputs M B PT where
  m := m
  hm := hm
  hm_adm := hm_adm
  CG := CG
  hCG := hCG
  green_asymp := hgreen
  c_wind := c_wind
  hc_wind := hc_wind
  Cw := Cw
  hCw := hCw
  v_layer := v_layer
  Clast := Clast
  hClast := hClast
  layer_matching := fun m' hm' s => by
    have hm'_ge1 : 1 ≤ m' := by rcases hm' with rfl | rfl <;> omega
    exact (hmatch_finite m' hm' s).trans
      (add_le_add le_rfl (finite_depth_winding_sum_le_tsum m' B.L c_wind Cw hm'_ge1 B.hL hc_wind hCw s))

/-- Direct unpinned-torus doubling comparison (`v1.tex:1530–1534`) combining
`TorusZMatchingBridge.torusZ_eq_pinnedTorusZ`, `TorusDrift.lemma_4_1_pinned_torus_proof`,
and `doubling_unnormalized_gaussian_exact`:
at every depth `s`, the `β⁻¹` asymptotic coefficients `A(n)` of `Real.log (torusZ M n β)`
satisfy `|4 A(n) - A(2n) - (3 d / 2) B_s| ≤ 4 Clast m + Clast (2 m) + 4 W(m) + W(2 m)`. -/
public theorem torusZ_doubling_matching_bound (M : PCMGroupRep)
    (B : BlockClosureExternalInputs M) (PT : PinnedTorusSystem M)
    (D : DriftExternalInputs M B PT) (s : ℕ)
    [NeZero (D.m * B.L ^ s)] [NeZero (2 * (D.m * B.L ^ s))] :
    let n := D.m * B.L ^ s
    let Bs := ∑ h ∈ Finset.range s, B.alpha h
    let W := fun m' : ℕ => ∑' j : ℕ,
      (1 + (j : ℝ)) ^ 2 * ((m' : ℝ) * (B.L : ℝ) ^ j) ^ 2 * D.Cw ^ (j + 1) *
        Real.exp (-D.c_wind * (m' : ℝ) * (B.L : ℝ) ^ j)
    (∀ β : ℝ, torusZ M n β = pinnedTorusZ M n β) ∧
    (∀ β : ℝ, torusZ M (2 * n) β = pinnedTorusZ M (2 * n) β) ∧
    |4 * PT.A_val n - PT.A_val (2 * n) - (3 * (M.dim : ℝ) / 2) * Bs| ≤
      4 * D.Clast D.m + D.Clast (2 * D.m) + 4 * W D.m + W (2 * D.m) := by
  intro n Bs W
  refine ⟨fun β => torusZ_eq_pinnedTorusZ M n β, fun β => torusZ_eq_pinnedTorusZ M (2 * n) β, ?_⟩
  have hm1 := D.layer_matching D.m (Or.inl rfl) s
  have hm2 := D.layer_matching (2 * D.m) (Or.inr rfl) s
  have h2n : 2 * D.m * B.L ^ s = 2 * n := by dsimp only [n]; ring
  rw [h2n] at hm2
  have hdoub := doubling_unnormalized_gaussian_exact M.dim D.m (D.v_layer s) Bs
  have hdiff :
      4 * PT.A_val n - PT.A_val (2 * n) - (3 * (M.dim : ℝ) / 2) * Bs =
      4 * (PT.A_val n - (D.v_layer s * (D.m : ℝ) ^ 2 -
          ((M.dim : ℝ) * ((D.m : ℝ) ^ 2 - 1) / 2) * Bs)) -
      (PT.A_val (2 * n) - (D.v_layer s * ((2 * D.m : ℕ) : ℝ) ^ 2 -
          ((M.dim : ℝ) * (((2 * D.m : ℕ) : ℝ) ^ 2 - 1) / 2) * Bs)) := by
    linarith [hdoub]
  rw [hdiff]
  have htri := abs_sub
    (4 * (PT.A_val n - (D.v_layer s * (D.m : ℝ) ^ 2 -
        ((M.dim : ℝ) * ((D.m : ℝ) ^ 2 - 1) / 2) * Bs)))
    (PT.A_val (2 * n) - (D.v_layer s * ((2 * D.m : ℕ) : ℝ) ^ 2 -
        ((M.dim : ℝ) * (((2 * D.m : ℕ) : ℝ) ^ 2 - 1) / 2) * Bs))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at htri
  have hcast : ((2 * D.m : ℕ) : ℝ) = 2 * (D.m : ℝ) := by push_cast; ring
  dsimp only [W] at *
  linarith [hm1, hm2, htri]

end PCMMassGap
