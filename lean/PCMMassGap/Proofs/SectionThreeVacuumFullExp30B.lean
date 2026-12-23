-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumMatch30B
public import PCMMassGap.Proofs.SectionThreeVacuumSlots30B
public import PCMMassGap.Proofs.SectionThreeVacuumFrame30B
public import PCMMassGap.Proofs.SectionThreeExtractList30B
public import PCMMassGap.Proofs.SectionThreeOrbitTorusLap30B
import Mathlib

/-!
# Section 3, the vacuum part: the expansion for the complete kernels has polynomial coefficients

* `PolyIn`: finite sums of a polynomial in the coarse field times a monomial in the fluctuation.
* `PolyIn.integral`: Gaussian means are polynomials in the coarse field.
* `ev_polyIn`: the coefficients of the vertices have this form on every torus.
* `full_expansion`: the expansion of `anchorLog` for the complete kernels, from `anchorLog_expansion`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical Filter

/-! ### 1. Polynomials in two groups of variables -/

section PolyIn

variable {A Ξ : Type} [Fintype A] [Fintype Ξ]

/-- A finite sum of polynomials of degree at most `N` in `Y` times monomials in `Z`. -/
def PolyIn (N : ℕ) (X : (A → ℝ) → (Ξ → ℝ) → ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (p : J → MvPolynomial A ℝ) (l : J → List Ξ), (∀ j, (p j).totalDegree ≤ N) ∧
    ∀ Y Z, X Y Z = ∑ j, (p j).eval Y * mprod Z (l j)

variable {N N' : ℕ} {X X' : (A → ℝ) → (Ξ → ℝ) → ℝ}

lemma PolyIn.mono (h : PolyIn N X) (hN : N ≤ N') : PolyIn N' X := by
  obtain ⟨J, i, p, l, h1, h2⟩ := h
  exact ⟨J, i, p, l, fun j => (h1 j).trans hN, h2⟩

lemma PolyIn.one : PolyIn (A := A) (Ξ := Ξ) 0 fun _ _ => 1 :=
  ⟨Unit, inferInstance, fun _ => 1, fun _ => [], fun _ => by simp, fun Y Z => by simp⟩

lemma PolyIn.mul (h : PolyIn N X) (h' : PolyIn N' X') : PolyIn (N + N') fun Y Z => X Y Z * X' Y Z := by
  obtain ⟨J, i, p, l, h1, h2⟩ := h
  obtain ⟨J', i', p', l', h1', h2'⟩ := h'
  refine ⟨J × J', inferInstance, fun j => p j.1 * p' j.2, fun j => l j.1 ++ l' j.2, fun j =>
    (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (h1 _) (h1' _)), fun Y Z => ?_⟩
  change X Y Z * X' Y Z = ∑ j : J × J', (p j.1 * p' j.2).eval Y * mprod Z (l j.1 ++ l' j.2)
  rw [h2, h2', Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul]
  unfold mprod
  rw [List.map_append, List.prod_append]; ring

lemma PolyIn.const_mul (h : PolyIn N X) (c : ℝ) : PolyIn N fun Y Z => c * X Y Z := by
  obtain ⟨J, i, p, l, h1, h2⟩ := h
  refine ⟨J, i, fun j => MvPolynomial.C c * p j, l, fun j => ?_, fun Y Z => ?_⟩
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]; exact h1 j
  · change c * X Y Z = ∑ j, (MvPolynomial.C c * p j).eval Y * mprod Z (l j)
    rw [h2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul, MvPolynomial.eval_C]; ring

lemma PolyIn.sum {κ : Type} [Fintype κ] {F : κ → (A → ℝ) → (Ξ → ℝ) → ℝ} (h : ∀ k, PolyIn N (F k)) :
    PolyIn N fun Y Z => ∑ k, F k Y Z := by
  choose J i p l h1 h2 using h
  refine ⟨Σ k, J k, inferInstance, fun j => p j.1 j.2, fun j => l j.1 j.2, fun j => h1 _ _, fun Y Z => ?_⟩
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun k _ => h2 k Y Z

lemma PolyIn.prod {κ : Type*} (S : Finset κ) {F : κ → (A → ℝ) → (Ξ → ℝ) → ℝ} {D : κ → ℕ}
    (h : ∀ k ∈ S, PolyIn (D k) (F k)) : PolyIn (∑ k ∈ S, D k) fun Y Z => ∏ k ∈ S, F k Y Z := by
  induction S using Finset.induction_on with
  | empty => simpa using PolyIn.one (A := A) (Ξ := Ξ)
  | insert a S ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

/-- A monomial in both groups of variables. -/
lemma PolyIn.word (w : List (A ⊕ Ξ)) : PolyIn w.length fun Y Z => mprod (Sum.elim Y Z) w := by
  induction w with
  | nil => simpa using PolyIn.one (A := A) (Ξ := Ξ)
  | cons a w ih =>
    have h1 : PolyIn 1 fun (Y : A → ℝ) (Z : Ξ → ℝ) => Sum.elim Y Z a := by
      rcases a with a | a
      · exact ⟨Unit, inferInstance, fun _ => MvPolynomial.X a, fun _ => [], fun _ => (MvPolynomial.totalDegree_X _).le,
          fun Y Z => by simp⟩
      · exact ⟨Unit, inferInstance, fun _ => 1, fun _ => [a], fun _ => by simp, fun Y Z => by simp [mprod]⟩
    simp only [mprod_cons, List.length_cons]
    rw [add_comm]
    exact h1.mul ih

/-- **Means are polynomials.** -/
lemma PolyIn.integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ζ : Ω → Ξ → ℝ}
    (hint : ∀ l : List Ξ, Integrable (fun ω => mprod (ζ ω) l) μ) (h : PolyIn N X) :
    ∃ p : MvPolynomial A ℝ, p.totalDegree ≤ N ∧ ∀ Y, p.eval Y = ∫ ω, X Y (ζ ω) ∂μ := by
  obtain ⟨J, i, p, l, h1, h2⟩ := h
  refine ⟨∑ j, MvPolynomial.C (∫ ω, mprod (ζ ω) (l j) ∂μ) * p j, ?_, fun Y => ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun j _ => (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]; exact h1 j
  · simp only [h2]
    rw [integral_finsetSum _ fun j _ => (hint (l j)).const_mul _, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, MvPolynomial.eval_C, integral_const_mul, mul_comm]

end PolyIn

/-! ### 2. Absolutely summable polynomials on a torus -/

section Ev

variable {A Ξ Λ : Type} [Fintype A] [Fintype Ξ]

/-- Words of bounded length are finitely many. -/
lemma word_finite (N : ℕ) : Finite {w : List (A ⊕ Ξ) // w.length ≤ N} := (List.finite_length_le (A ⊕ Ξ) N).to_subtype

noncomputable instance wordFintype (N : ℕ) : Fintype {w : List (A ⊕ Ξ) // w.length ≤ N} :=
  @Fintype.ofFinite _ (word_finite N)

/-- A sum over infinitely many monomials of bounded degree in finitely many variables is a polynomial. -/
lemma ev_polyIn {P : Fam Λ} {N : ℕ} (hs : Summable fun i => |(P.a i).1|) (hlen : ∀ i, (P.m i).length ≤ N)
    (π : Λ → A ⊕ Ξ) (hsum : ∀ (Y : A → ℝ) (Z : Ξ → ℝ), Summable (P.term fun x => Sum.elim Y Z (π x))) :
    PolyIn N fun Y Z => (P.ev fun x => Sum.elim Y Z (π x)).1 := by
  let cls : P.ι → {w : List (A ⊕ Ξ) // w.length ≤ N} := fun i => ⟨(P.m i).map π, by rw [List.length_map]; exact hlen i⟩
  have h1 : ∀ (Y : A → ℝ) (Z : Ξ → ℝ), (P.ev fun x => Sum.elim Y Z (π x)).1 =
      ∑ w : {w : List (A ⊕ Ξ) // w.length ≤ N}, (∑' i, if cls i = w then (P.a i).1 else 0) *
        mprod (Sum.elim Y Z) w.1 := fun Y Z => by
    rw [← tsum_fiber hs cls fun w => mprod (Sum.elim Y Z) w.1]
    unfold Fam.ev
    refine (((hsum Y Z).hasSum.map (AddMonoidHom.fst ℝ ℝ) continuous_fst).tsum_eq.symm).trans (tsum_congr fun i => ?_)
    simp only [Function.comp, AddMonoidHom.coe_fst, Fam.term, Prod.smul_fst, smul_eq_mul, cls]
    unfold mprod
    rw [List.map_map, mul_comm]; rfl
  simp only [h1]
  exact PolyIn.sum fun w => ((PolyIn.word w.1).mono w.2).const_mul _

end Ev

/-! ### 3. The coefficients -/

section Coef

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ β B r : ℝ}
  {s : DI M L σ β} {V : Fin 4 → Fam (Leg M.dim)} {m : ℕ} [NeZero m]

/-- Class of a letter on the torus, seen from an anchor. -/
def legCls (L m : ℕ) {d : ℕ} (O : LatticeSite) : Leg d → (TorusSite m × Fin d) ⊕ (TorusSite (m * L) × Fin d)
  | .inl p => .inl (projTorus m (shC O p).1, p.2)
  | .inr p => .inr (projTorus (m * L) (shF L O p).1, p.2)

lemma legCls_eq (O : LatticeSite) (Y : TorusSite m → Fin M.dim → ℝ)
    (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) :
    shFld L O (zFld (L := L) Y Z) = fun x => Sum.elim (fun q => Y q.1 q.2) (fun q => Z q) (legCls L m O x) := by
  funext x; rcases x with p | p <;> rfl

/-- The coefficients of the vertices, as functions of both fields. -/
lemma coef_polyIn (hV : VertexOrders M T fam spec s τ B r V) (hτ : 0 ≤ τ) (O : LatticeSite) (j : Fin 4) :
    PolyIn (j + 3) fun (Y : TorusSite m × Fin M.dim → ℝ) (Z : TorusSite (m * L) × Fin M.dim → ℝ) =>
      ((V j).ev fun x => Sum.elim Y Z (legCls L m O x)).1 := by
  have hw : ∀ x, 1 ≤ lwt (d := M.dim) L τ 0 x := fun x => one_le_lwt L hτ 0 x
  have hs : Summable fun i => |((V j).a i).1| := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun i => ?_)
      ((hV.norm j).summable s.hA fun x => zero_le_one.trans (hw x))
    have h1 : |((V j).a i).1| ≤ pairNorm s.A ((V j).a i) := (norm_fst_le _).trans (norm_le_pairNorm s.hA _)
    exact h1.trans (le_mul_of_one_le_right (pairNorm_nonneg s.hA _) (one_le_mprod hw _))
  refine ev_polyIn hs (fun i => (hV.len j i).1) _ fun Y Z => ?_
  set S : ℝ := 1 + ∑ q, |Sum.elim Y Z q| with hS
  have hS1 : 1 ≤ S := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ((hV.norm j).norm_ev_le_deg s.hA hw (n := 6) (fun i => by have := (hV.len j i).1; omega) hS1 fun x => ?_).1
  have h1 := Finset.single_le_sum (f := fun q => |Sum.elim Y Z q|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ (legCls L m O x))
  refine le_trans ?_ (le_mul_of_one_le_right (by linarith) (hw x))
  linarith

/-- Connected parts of polynomial moment functions are polynomials. -/
lemma ursell_poly {A : Type} {κ : Type} [DecidableEq κ] {N D : (A → ℝ) → Finset κ → ℝ} {d₀ : ℕ} {e : κ → ℕ}
    (hN : ∀ S : Finset κ, ∃ p : MvPolynomial A ℝ, p.totalDegree ≤ d₀ + ∑ t ∈ S, e t ∧ ∀ Y, p.eval Y = N Y S)
    (hD : ∀ S : Finset κ, ∃ p : MvPolynomial A ℝ, p.totalDegree ≤ ∑ t ∈ S, e t ∧ ∀ Y, p.eval Y = D Y S) (S : Finset κ) :
    ∃ p : MvPolynomial A ℝ, p.totalDegree ≤ d₀ + ∑ t ∈ S, e t ∧ ∀ Y, p.eval Y = ursell (N Y) (D Y) S := by
  induction S using Finset.strongInduction with
  | H S ih =>
    choose q hq1 hq2 using ih
    obtain ⟨p, hp1, hp2⟩ := hN S
    choose q' hq1' hq2' using hD
    refine ⟨p - ∑ T ∈ S.ssubsets.attach, q T.1 (Finset.mem_ssubsets.mp T.2) * q' (S \ T.1), ?_, fun Y => ?_⟩
    · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le hp1 ?_)
      refine MvPolynomial.totalDegree_finsetSum_le fun T _ => (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hT := (Finset.mem_ssubsets.mp T.2).1
      have h1 := hq1 T.1 (Finset.mem_ssubsets.mp T.2)
      have h2 := hq1' (S \ T.1)
      have h3 := Finset.sum_sdiff (f := e) hT
      omega
    · rw [ursell_eq, map_sub, hp2, map_sum]
      congr 1
      rw [← Finset.sum_attach S.ssubsets fun T => ursell (N Y) (D Y) T * D Y (S \ T)]
      exact Finset.sum_congr rfl fun T _ => by rw [map_mul, hq2, hq2']

/-- A connected expectation of polynomials is a polynomial. -/
lemma cexp_poly {A Ξ : Type} [Fintype A] [Fintype Ξ] {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {ζ : Ω → Ξ → ℝ}
    (hint : ∀ l : List Ξ, Integrable (fun ω => mprod (ζ ω) l) μ) {n : ℕ} {f : Fin (n + 1) → (A → ℝ) → (Ξ → ℝ) → ℝ}
    {e : Fin (n + 1) → ℕ} (hf : ∀ t, PolyIn (e t) (f t)) :
    ∃ p : MvPolynomial A ℝ, p.totalDegree ≤ e 0 + ∑ t : Fin n, e t.succ ∧
      ∀ Y, p.eval Y = cexp μ fun t ω => f t Y (ζ ω) := by
  have hprod : ∀ S : Finset (Fin n), PolyIn (∑ t ∈ S, e t.succ) fun Y Z => ∏ t ∈ S, f t.succ Y Z :=
    fun S => PolyIn.prod S fun t _ => hf _
  exact ursell_poly (A := A) (κ := Fin n) (N := fun Y S => ∫ ω, f 0 Y (ζ ω) * ∏ t ∈ S, f t.succ Y (ζ ω) ∂μ)
    (D := fun Y S => ∫ ω, ∏ t ∈ S, f t.succ Y (ζ ω) ∂μ) (d₀ := e 0) (e := fun t => e t.succ)
    (fun S => ((hf 0).mul (hprod S)).integral hint) (fun S => (hprod S).integral hint) Finset.univ

/-- **The coefficients of the anchored logarithm are polynomials in the coarse field.** -/
theorem expCoef_poly (hV : VertexOrders M T fam spec s τ B r V) (hτ : 0 ≤ τ)
    {μ : Measure (EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim))}
    (hint : ∀ l : List (TorusSite (m * L) × Fin M.dim), Integrable (fun Z => mprod (fun q => Z q) l) μ) {k : ℕ}
    (hk : k ≤ 4) :
    ∃ p : MvPolynomial (TorusSite m × Fin M.dim) ℝ, p.totalDegree ≤ 16 ∧ ∀ Y : TorusSite m → Fin M.dim → ℝ,
      p.eval (fun q => Y q.1 q.2) = expCoef μ (vCo (L := L) V Y) (wCo (L := L) V Y) k := by
  -- the anchored vertex and the total vertex
  let v : Fin 4 → (TorusSite m × Fin M.dim → ℝ) → (TorusSite (m * L) × Fin M.dim → ℝ) → ℝ := fun j Y Z =>
    ((V j).ev fun x => Sum.elim Y Z (legCls L m 0 x)).1
  let w : Fin 4 → (TorusSite m × Fin M.dim → ℝ) → (TorusSite (m * L) × Fin M.dim → ℝ) → ℝ := fun j Y Z =>
    ∑ O : TorusSite m, ((V j).ev fun x => Sum.elim Y Z (legCls L m (cen O) x)).1
  have hv : ∀ j : Fin 4, PolyIn (j + 3) (v j) := fun j => coef_polyIn hV hτ 0 j
  have hw : ∀ j : Fin 4, PolyIn (j + 3) (w j) := fun j => PolyIn.sum fun O => coef_polyIn hV hτ (cen O) j
  have hvc : ∀ (Y : TorusSite m → Fin M.dim → ℝ) j (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)),
      vCo (L := L) V Y j Z = v j (fun q => Y q.1 q.2) fun q => Z q := fun Y j Z => by
    unfold vCo
    rw [← shFld_zero (L := L) (zFld (L := L) Y Z), legCls_eq]
  have hwc : ∀ (Y : TorusSite m → Fin M.dim → ℝ) j (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)),
      wCo (L := L) V Y j Z = w j (fun q => Y q.1 q.2) fun q => Z q := fun Y j Z => by
    unfold wCo
    exact Finset.sum_congr rfl fun O _ => by rw [legCls_eq]
  -- one connected expectation
  have hc : ∀ (n : ℕ) (js : Fin (n + 1) → Fin 4), ∃ p : MvPolynomial (TorusSite m × Fin M.dim) ℝ,
      p.totalDegree ≤ (js 0 + 3) + ∑ t : Fin n, ((js t.succ : ℕ) + 3) ∧ ∀ Y : TorusSite m → Fin M.dim → ℝ,
        p.eval (fun q => Y q.1 q.2) = cexp μ (pickVW (vCo (L := L) V Y) (wCo (L := L) V Y) js) := fun n js => by
    let f : Fin (n + 1) → (TorusSite m × Fin M.dim → ℝ) → (TorusSite (m * L) × Fin M.dim → ℝ) → ℝ :=
      Fin.cons (v (js 0)) fun t => w (js t.succ)
    have hf : ∀ t, PolyIn ((js t : ℕ) + 3) (f t) := fun t => by
      refine Fin.cases ?_ (fun t => ?_) t
      · exact hv (js 0)
      · exact hw (js t.succ)
    obtain ⟨p, hp1, hp2⟩ := cexp_poly (ζ := fun (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) q => Z q) hint hf
    refine ⟨p, hp1, fun Y => ?_⟩
    rw [hp2]
    congr 1
    funext t Z
    refine Fin.cases ?_ (fun t => ?_) t
    · exact (hvc Y (js 0) Z).symm
    · exact (hwc Y (js t.succ) Z).symm
  choose p hp1 hp2 using hc
  refine ⟨∑ n ∈ Finset.range 4, MvPolynomial.C ((-1) ^ n / ((n + 1).factorial : ℝ)) *
    ∑ js : Fin (n + 1) → Fin 4, if pickOrd js = k then p n js else 0, ?_, fun Y => ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun n _ => (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine MvPolynomial.totalDegree_finsetSum_le fun js _ => ?_
    split_ifs with h
    · refine (hp1 n js).trans ?_
      unfold pickOrd at h
      rw [Fin.sum_univ_succ] at h
      have h1 : ∑ t : Fin n, ((js t.succ : ℕ) + 3) = ∑ t : Fin n, ((js t.succ : ℕ) + 1) + 2 * n := by
        have : ∀ t : Fin n, (js t.succ : ℕ) + 3 = ((js t.succ : ℕ) + 1) + 2 := fun t => by omega
        simp only [this]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      have h2 : n ≤ ∑ t : Fin n, ((js t.succ : ℕ) + 1) := by
        calc n = ∑ _t : Fin n, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum fun t _ => by omega
      omega
    · simp
  · unfold expCoef
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, MvPolynomial.eval_C, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun js _ => ?_
    split_ifs
    · exact hp2 n js Y
    · exact map_zero _

/-- Monomials in the fluctuation are integrable. -/
lemma integrable_mprod_law (hL : 6 ≤ L) (hhist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350) (h : ℕ)
    (l : CanonLists M σ) (w : List (TorusSite (m * L) × Fin M.dim)) :
    Integrable (fun Z => mprod (fun q => Z q) w) ((fullModel T fam spec h l).law m) := by
  rw [law_full]
  have hprec := isPrec_colorCov hL fam hhist h m M.dim
  set c := holePrecLowerConst L with hc
  have hc0 : 0 < c := holePrecLowerConst_pos hL
  obtain ⟨C, hC⟩ := zN_pow_le (M := M) (L := L) (m := m) le_rfl (show 0 < c / 4 by positivity) w.length
  have h1 := (hprec.integrable_exp_sq (a := c / 4) (by linarith)).const_mul C
  refine h1.mono' (measurable_mprod (ζ := fun (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) q => Z q)
    (fun q => (measurable_pi_apply q).comp (PiLp.continuous_ofLp 2 _).measurable) w).aestronglyMeasurable
    (Eventually.of_forall fun Z => ?_)
  rw [Real.norm_eq_abs]
  refine le_trans ?_ (hC Z)
  have h2 : ∀ q, |Z q| ≤ zN (L := L) 0 Z * 1 := fun q => by
    have h3 := Finset.single_le_sum (f := fun q => |Z q|) (fun _ _ => abs_nonneg _) (Finset.mem_univ q)
    unfold zN
    dsimp only at h3
    linarith
  refine (abs_mprod_le (w := fun _ => 1) h2 w).trans (le_of_eq ?_)
  simp [mprod]

end Coef

/-! ### 4. The regime -/

/-- The expansion for the complete kernels exists on every torus. -/
theorem full_expansion (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (K : O4Consts)
    (d0 : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    VacRegime M hM T K d0 σ fun 𝒟 _ => ∀ (m : ℕ) [NeZero m], 4 ≤ m → ∃ c, 𝒟.FullExp m c := by
  have hm := K.m_op_pos
  obtain ⟨L₀, hL₀⟩ := exists_nat_ge (1350 * K.C_hist / K.m_op ^ 2)
  obtain ⟨ε₀, hε₀, -, -, hdec⟩ := torusC_decay_uniform K
  refine VacRegime.of_frame L₀ fun fr hfr β hβ => ⟨0, 0, fun Cadm P _ _ ε _ => ?_⟩
  have hTe : fr.T = T := hfr.T_eq
  obtain ⟨hL, δ, hδ, hδ_le, hspec⟩ := hfr.spec_eq
  have hK := hfr.consts
  have hop : fr.fam.m_op = K.m_op := hK.1
  have hhc : fr.fam.C_hist = K.C_hist := hK.2.2.2.2.2.1
  have hLpos : (0 : ℝ) < fr.L := Nat.cast_pos.mpr (NeZero.pos fr.L)
  have hhist : fr.fam.C_hist / (fr.fam.m_op ^ 2 * (fr.L : ℝ)) ≤ 1 / 1350 := by
    rw [hop, hhc, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : 1350 * K.C_hist / K.m_op ^ 2 ≤ fr.L := hL₀.trans (by exact_mod_cast hfr.L_le)
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  set τ : ℝ := min (ε₀ / 16) (min (K.m_op / 7) (σ / 7)) with hτ
  have hτ0 : 0 < τ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hτ1 : τ ≤ ε₀ / 16 := min_le_left _ _
  have hτ2 : τ ≤ K.m_op / 7 := (min_le_right _ _).trans (min_le_left _ _)
  have hτ3 : τ ≤ σ / 7 := (min_le_right _ _).trans (min_le_right _ _)
  have hcs : 0 ≤ covSize fr.L := by unfold covSize; positivity
  obtain ⟨Kc, hKc, hpair⟩ := C_pair_le (fam := fr.fam) hL hcs
    (fun h x y => planeC_decay hL fr.fam (fun h m _ x y => hdec hL fr.fam hK hhist h m x y) h x y) hε₀.le
  have H : StepCtx M T fr.L fr.fam fr.spec τ :=
    { frame := hT
      six := hL
      wt := fun p => by rw [hspec]; rfl
      τ_pos := hτ0
      τ_op := by rw [hop]; linarith
      cov := ⟨Kc, hKc, fun h A hA hh x y => (hpair h A hA hh x y).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith)
          (div_nonneg (latDist_nonneg_oc _ _) hLpos.le))) (by linarith))⟩ }
  have hproj : Measurable fun cfg : (Fin fr.L × Fin fr.L) → M.G => fr.spec.proj (blockMatrixMean M fr.spec cfg) := by
    rw [hspec]
    exact smoothL5GroupObsSpec_proj_meas M hM fr.L hL δ hδ _
  have hστ : 7 * τ ≤ σ * fr.L := by
    have h1 : (1 : ℝ) ≤ fr.L := by exact_mod_cast NeZero.pos fr.L
    nlinarith
  obtain ⟨Bv, r, hBv, hr, -, hVall⟩ := exists_vertexOrders (σ := σ) (β := β) H hστ
  refine Eventually.of_forall fun H' h b lists lists' al ka hD m _ _ => ?_
  set 𝒟 := fr.data Cadm P H' h b lists lists' al ka
  have hcap : 𝒟.lists.CapLe β := hD.cap
  have hpc : ∀ {ι : Type} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (c : WeightedL1 ι w), weightedL1Norm c ≤ β →
      ∀ S : Finset ι, ∑ p ∈ S, pairNorm 0 (c.coeff p, c.coeff p) * w p ≤ β := fun hw c hc S => by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_)) ((Extract.sum_coeff_le hw c S).trans hc)
    unfold pairNorm
    rw [zero_mul, add_zero, Prod.norm_mk, max_self, Real.norm_eq_abs]
  have hpw : ∀ {n : ℕ} (p : (Fin n → Fin M.dim) × (Fin n → LatticeSite)), 0 ≤ pathWeight σ (pathParam p.2) := fun p => by
    unfold pathWeight; positivity
  have hqw : ∀ p : LatticeSite × LatticeSite, 0 ≤ quadPacketWeight σ p := fun p => (quadPacketWeight_pos σ p).le
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hcap
  let s : DI M fr.L σ β := ⟨h, 0, le_rfl, by simp, lists, lists, ⟨hpc hpw _ c1, hpc hqw _ c2, hpc hpw _ c3, hpc hpw _ c4,
    hpc hpw _ c5, hpc hpw _ c6, hpc hqw _ c7⟩⟩
  obtain ⟨V, hV⟩ := hVall s
  set 𝒮 := fullModel T fr.fam fr.spec h lists with h𝒮
  have hfull : 𝒟.full = 𝒮 := by
    change fullModel fr.T fr.fam fr.spec h lists = _
    rw [hTe]
  have hint : ∀ w : List (TorusSite (m * fr.L) × Fin M.dim),
      Integrable (fun Z => mprod (fun q => Z q) w) (𝒮.law m) := fun w => integrable_mprod_law hL hhist h lists w
  have hpoly : ∀ k : Fin 5, ∃ p : MvPolynomial (TorusSite m × Fin M.dim) ℝ, p.totalDegree ≤ 16 ∧
      ∀ Y : TorusSite m → Fin M.dim → ℝ, p.eval (fun q => Y q.1 q.2) =
        if (k : ℕ) = 0 then 0 else expCoef (𝒮.law m) (vCo (L := fr.L) V Y) (wCo (L := fr.L) V Y) k := fun k => by
    split_ifs
    · exact ⟨0, by simp, fun Y => map_zero _⟩
    · exact expCoef_poly hV hτ0.le hint (by omega)
  choose c hc1 hc2 using hpoly
  refine ⟨c, hc1, fun Y => ?_⟩
  set R₀ : ℝ := 1 + ∑ q : TorusSite m × Fin M.dim, |Y q.1 q.2| with hR₀
  have hR₀1 : 1 ≤ R₀ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hY : ∀ x a, |Y x a| ≤ R₀ := fun x a => by
    have h1 := Finset.single_le_sum (f := fun q : TorusSite m × Fin M.dim => |Y q.1 q.2|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (x, a))
    dsimp only at h1
    linarith
  obtain ⟨r₀, hr₀, hexp⟩ := anchorLog_expansion (β := β) H hσ.le hhist hproj (by linarith : 0 < R₀) hBv hr
  refine ⟨r₀, hr₀, fun r₁ hr₁ hr₁0 => ?_⟩
  obtain ⟨C', g₁, hC', hg₁, hbd⟩ := hexp s V hV r₁ hr₁ hr₁0 m
  rw [hfull]
  simp only [hc2]
  have hbig : (fun g : ℝ => 𝒮.anchorLog m r₁ g Y - ∑ k : Fin 5, (if (k : ℕ) = 0 then 0 else
      expCoef (𝒮.law m) (vCo (L := fr.L) V Y) (wCo (L := fr.L) V Y) k) * g ^ (k : ℕ))
        =O[nhdsWithin 0 (Set.Ioi 0)] fun g : ℝ => g ^ 5 := by
    refine Asymptotics.IsBigO.of_bound C' ?_
    have hz : Tendsto (fun g : ℝ => g) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    filter_upwards [eventually_mem_nhdsWithin, hz.eventually (gt_mem_nhds hg₁)] with g hg hg1
    have hg0 : 0 < g := hg
    have h1 := hbd Y hY g hg0 hg1.le
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    refine le_trans (le_of_eq ?_) h1
    congr 2
    rw [show Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide, Fin.sum_univ_five]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    have e0 : ((0 : Fin 5) : ℕ) = 0 := rfl
    have e1 : ((1 : Fin 5) : ℕ) = 1 := rfl
    have e2 : ((2 : Fin 5) : ℕ) = 2 := rfl
    have e3 : ((3 : Fin 5) : ℕ) = 3 := rfl
    have e4 : ((4 : Fin 5) : ℕ) = 4 := rfl
    rw [e0, e1, e2, e3, e4, ite_eq_left rfl, ite_eq_right (by norm_num), ite_eq_right (by norm_num),
      ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
    ring
  exact hbig.trans_isLittleO (Asymptotics.isLittleO_pow_pow (by norm_num : 4 < 5) |>.mono nhdsWithin_le_nhds)

end PCMMassGap
