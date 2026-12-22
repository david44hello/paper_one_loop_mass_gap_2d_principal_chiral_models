-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.BlockOpsPrecA

/-!
# Block operators, step 1g: `[SharpO4, Lemma 4.1]` for the kernels

`exists_precision`: the precisions and the conditional means of all depths, with their identities and bounds.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Filter

namespace BKer

variable {prof : SmoothL5Profile1D}

/-- An even differentiable function has the derivative zero at zero. -/
lemma hasDerivAt_even {g : ℂ → ℂ} (hg : DifferentiableAt ℂ g 0) (he : ∀ t, g (-t) = g t) : HasDerivAt g 0 0 := by
  have h1 := hg.hasDerivAt
  have h2 : HasDerivAt (fun t => g (-t)) (deriv g 0 * -1) 0 := by
    have h3 : HasDerivAt g (deriv g 0) (-(0 : ℂ)) := by simpa using h1
    exact h3.comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
  rw [show (fun t => g (-t)) = g from funext he] at h2
  have h4 := h1.unique h2
  have h5 : deriv g 0 = 0 := by
    have : 2 * deriv g 0 = 0 := by linear_combination h4
    simpa using this
  rwa [h5] at h1

namespace Good

variable {δ CZ c C4 : ℝ} {L : ℕ} (H : Good prof δ CZ c C4 L) (h0 : KClass δ CZ c lapZ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hCZ : 0 < CZ) (hc : 0 < c)
  (hC4 : 0 < C4)

/-! ### The kernels -/

include H h0 hδ hδ1 hCZ in
/-- The precisions as kernels. -/
lemma K_kernels (hC4 : 0 < C4) : ∃ K : ℕ → BKer, (∀ h (p : ℝ × ℝ), sym (K h) p = KZ prof L h (p.1, p.2)) ∧
    HBd (1 / (L : ℝ)) (δ / 4) ((96 + 1024 * CZ) * expSum (δ / 4)) K := by
  have hL0 := H.L0
  have hrr : ∀ z ∈ strip δ, rr z ≤ 32 ∧ rr z ^ 2 ≤ 1024 := fun z hz => by
    have h1 := rr_le z (by linarith [hz.1]) (by linarith [hz.2])
    have h2 := rr_nonneg z
    exact ⟨h1, by nlinarith⟩
  have hbd : ∀ h, ∀ z ∈ strip δ, ‖KZ prof L h z‖ ≤ 96 + 1024 * CZ := fun h z hz => by
    have h1 := (H.cls h0 h).near z hz
    have h2 := norm_lapZ_le (z := z) (by linarith [(le_abs_self _).trans hz.1.le]) (by linarith [(le_abs_self _).trans hz.2.le])
    have h3 := norm_add_le (KZ prof L h z - lapZ z) (lapZ z)
    rw [sub_add_cancel] at h3
    obtain ⟨h4, h5⟩ := hrr z hz
    nlinarith
  have hker : ∀ h, ∃ f : BKer, (∀ p : ℝ × ℝ, sym f p = KZ prof L h (p.1, p.2)) ∧ Pt (δ / 2) (96 + 1024 * CZ) f := fun h =>
    exists_kernel_of_bound (by positivity) (by linarith) (H.cls h0 h).diff (H.cls h0 h).per1 (H.cls h0 h).per2
      (fun z _ => class_neg_conj (H.cls h0 h) z) (hbd h)
  choose K hK hKb using hker
  refine ⟨K, hK, fun h => ?_, fun h h' hh => ?_⟩
  · have := (hKb h).toBd (b := δ / 4) (by linarith)
    rwa [show δ / 2 - δ / 4 = δ / 4 by ring] at this
  · obtain ⟨j, rfl⟩ : ∃ j, h' = j + h := ⟨h' - h, by omega⟩
    have hq : 0 ≤ (1 / (L : ℝ)) ^ h := by positivity
    obtain ⟨g, hg, hgb⟩ := exists_kernel_of_bound (a := δ / 2) (δ := δ) (C := (96 + 1024 * CZ) * (1 / (L : ℝ)) ^ h)
      (F := fun z => KZ prof L (j + h) z - KZ prof L h z) (by positivity) (by linarith)
      ((H.cls h0 (j + h)).diff.sub (H.cls h0 h).diff) (fun z => by simp only [(H.cls h0 (j + h)).per1, (H.cls h0 h).per1])
      (fun z => by simp only [(H.cls h0 (j + h)).per2, (H.cls h0 h).per2])
      (fun z _ => by simp only [class_neg_conj (H.cls h0 (j + h)), class_neg_conj (H.cls h0 h), map_sub]) fun z hz => by
        refine (H.hist h0 hCZ hC4 h j z hz).trans ?_
        obtain ⟨h4, h5⟩ := hrr z hz
        calc _ ≤ CZ * (1 / (L : ℝ)) ^ h * 1024 := mul_le_mul_of_nonneg_left h5 (by positivity)
          _ = 1024 * CZ * (1 / (L : ℝ)) ^ h := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hq
    have e : K (j + h) - K h = g := sym_ext fun p => by rw [sym_sub, hK, hK, hg]
    rw [e]
    have := hgb.toBd (b := δ / 4) (by linarith)
    rw [show δ / 2 - δ / 4 = δ / 4 by ring] at this
    exact this.mono le_rfl (le_of_eq (by ring))

include H h0 hδ hδ1 hCZ hC4 in
/-- The conditional means as kernels. -/
lemma pi_kernels {C : ℝ} (hC : 0 ≤ C) (hpi : ∀ B ≥ 0, ∀ G : ℂ × ℂ → ℂ,
    DifferentiableOn ℂ G (strip (δ / L)) → (∀ z, G (z.1 + 2 * Real.pi, z.2) = G z) → (∀ z, G (z.1, z.2 + 2 * Real.pi) = G z) →
    (∀ z ∈ strip (δ / L), G (-(starRingEnd ℂ) z.1, -(starRingEnd ℂ) z.2) = (starRingEnd ℂ) (G z)) → (∀ z ∈ strip (δ / L), ‖G z‖ ≤ B) →
    ∃ f : BKer, (∀ p : ℝ × ℝ, sym f p = tZ prof L p.1 * tZ prof L p.2 * G (p.1, p.2)) ∧
      ∀ i k : ℕ, i + k ≤ 3 → Pt (δ / 2 / L) (C * (B / (L : ℝ) ^ 2) * (1 / (L : ℝ)) ^ (i + k)) (dd 0 ^ i * dd 1 ^ k * f)) :
    ∃ π : ℕ → BKer, (∀ h (p : ℝ × ℝ), sym (π h) p = tZ prof L p.1 * tZ prof L p.2 * ratZ prof L (KZ prof L h) (p.1, p.2)) ∧
      HSm L 3 0 (δ / 2) (C * C4 * (1 + CZ)) π := by
  have hL0 := H.L0
  have hker := fun h => hpi (C4 * (L : ℝ) ^ 2) (by positivity) (ratZ prof L (KZ prof L h)) (H.rat _ (H.cls h0 h)).1 (H.rat_per (H.cls h0 h)).1
    (H.rat_per (H.cls h0 h)).2 (fun z _ => H.rat_neg_conj (H.cls h0 h) z) (H.rat _ (H.cls h0 h)).2
  choose π hπ hπb using hker
  refine ⟨π, hπ, fun h i k hik => ?_, fun h h' hh i k hik => ?_⟩
  · refine (hπb h i k hik).mono le_rfl ?_
    rw [zero_add]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [mul_div_cancel_right₀ _ (by positivity : (L : ℝ) ^ 2 ≠ 0)]
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  · obtain ⟨j, rfl⟩ : ∃ j, h' = j + h := ⟨h' - h, by omega⟩
    have hq : 0 ≤ (1 / (L : ℝ)) ^ h := by positivity
    have k1 := H.cls h0 (j + h)
    have k2 := H.cls h0 h
    have hcon := (H.con _ _ k1 k2 (CZ * (1 / (L : ℝ)) ^ h) (by positivity) (H.hist h0 hCZ hC4 h j)).2
    obtain ⟨g, hg, hgb⟩ := hpi (C4 * (L : ℝ) ^ 2 * (CZ * (1 / (L : ℝ)) ^ h)) (by positivity)
      (fun z => ratZ prof L (KZ prof L (j + h)) z - ratZ prof L (KZ prof L h) z) ((H.rat _ k1).1.sub (H.rat _ k2).1)
      (fun z => by simp only [(H.rat_per k1).1, (H.rat_per k2).1]) (fun z => by simp only [(H.rat_per k1).2, (H.rat_per k2).2])
      (fun z _ => by simp only [H.rat_neg_conj k1, H.rat_neg_conj k2, map_sub]) hcon
    have e : π (j + h) - π h = g := sym_ext fun p => by rw [sym_sub, hπ, hπ, hg]; ring
    rw [e]
    refine (hgb i k hik).mono le_rfl ?_
    rw [zero_add]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have e2 : C4 * (L : ℝ) ^ 2 * (CZ * (1 / (L : ℝ)) ^ h) / (L : ℝ) ^ 2 = C4 * CZ * (1 / (L : ℝ)) ^ h := by field_simp
    rw [e2]
    calc C * (C4 * CZ * (1 / (L : ℝ)) ^ h) = C * C4 * CZ * (1 / (L : ℝ)) ^ h := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hq

/-! ### Constants and affine functions -/

section Affine

variable {K : ℂ × ℂ → ℂ} (hK : KClass δ CZ c K) {π : BKer}

include H hK in
lemma rat_even (z : ℂ × ℂ) : ratZ prof L K (-z.1, -z.2) = ratZ prof L K z := by
  have hS := H.inv _ hK
  have h1 : K (-z.1, -z.2) = K z := by rw [hK.even1 (z.1, -z.2), hK.even2]
  have h2 : stepZ prof L K ((L : ℂ) * -z.1, (L : ℂ) * -z.2) = stepZ prof L K (L * z.1, L * z.2) := by
    rw [mul_neg, mul_neg, hS.even1 ((L : ℂ) * z.1, -((L : ℂ) * z.2)), hS.even2 ((L : ℂ) * z.1, (L : ℂ) * z.2)]
  have h3 : betaZ prof L (-z.1, -z.2) = betaZ prof L z := by rw [betaZ_even1 (z.1, -z.2), betaZ_even2]
  simp only [ratZ, h1, h2, h3]

include H hK hc hδ in
/-- The nonzero aliases of zero are not zeros of the precision. -/
lemma alias_ne {l : ℕ × ℕ} (hl : l ∈ box L) (hl0 : l ≠ (0, 0)) : K (ali L (0, 0) l) ≠ 0 := by
  have hL0 := H.L0
  intro h
  have e : ali L ((0 : ℂ), (0 : ℂ)) l = (((2 * Real.pi * l.1 / L : ℝ) : ℂ), ((2 * Real.pi * l.2 / L : ℝ) : ℂ)) := by simp [ali]
  rw [e] at h
  obtain ⟨a, b, ha, hb⟩ := lapR_eq_zero ((K_zero_iff hδ hc hK (2 * Real.pi * l.1 / L, 2 * Real.pi * l.2 / L)).1 h)
  simp only [box, Finset.mem_product, Finset.mem_range] at hl
  have key : ∀ (i : ℕ) (a : ℤ), i < L → 2 * Real.pi * i / L = 2 * Real.pi * a → i = 0 := fun i a hi h1 => by
    rw [div_eq_iff hL0.ne'] at h1
    have h3 : 2 * Real.pi * (i : ℝ) = 2 * Real.pi * (L * (a : ℝ)) := by linarith
    have h4 : (i : ℝ) = L * (a : ℝ) := mul_left_cancel₀ (by positivity) h3
    have h5 : (i : ℤ) = L * a := by exact_mod_cast h4
    have h6 := Int.eq_zero_of_abs_lt_dvd ⟨a, h5⟩ (by rw [abs_lt]; constructor <;> omega)
    omega
  exact hl0 (Prod.ext (key _ _ hl.1 ha) (key _ _ hl.2 hb))

include H hK hδ in
lemma step_zero : stepZ prof L K (0, 0) = 0 ∧ ratZ prof L K (0, 0) = (L : ℂ) ^ 2 := by
  have h1 : K (0, 0) = 0 := by
    have h2 := hK.near (0, 0) ⟨by simpa using hδ, by simpa using hδ⟩
    simpa [lapZ, rr, dZ] using h2
  constructor
  · rw [stepZ, ite_eq_left ⟨(0, 0), mem_box_zero H.Lne, by rw [ali_zero, dv]; simpa using h1⟩]
  · rw [ratZ, ite_eq_left h1, betaZ, bZ_zero H.ten]; simp

/-- The term of the alias `l` in the symbol of the restricted translate. -/
noncomputable def termT (prof : SmoothL5Profile1D) (L : ℕ) (K : ℂ × ℂ → ℂ) (x : LatticeSite) (u1 u2 : ℂ) (l : ℕ × ℕ) (t : ℂ) : ℂ :=
  Complex.exp (Complex.I * ((ali L (t * u1, t * u2) l).1 * x.1 + (ali L (t * u1, t * u2) l).2 * x.2)) *
    (tZ prof L (ali L (t * u1, t * u2) l).1 * tZ prof L (ali L (t * u1, t * u2) l).2 * ratZ prof L K (ali L (t * u1, t * u2) l))

include H hK hc hδ in
lemma termT_alias (x : LatticeSite) (u1 u2 : ℂ) {l : ℕ × ℕ} (hl : l ∈ box L) (hl0 : l ≠ (0, 0)) :
    termT prof L K x u1 u2 l 0 = 0 ∧ HasDerivAt (termT prof L K x u1 u2 l) 0 0 := by
  have hL0 := H.L0
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast H.Lne
  have hS := H.inv _ hK
  have hne := H.alias_ne hδ hc hK hl hl0
  have hw0 : ali L ((0 : ℂ) * u1, (0 : ℂ) * u2) l = ali L (0, 0) l := by simp
  have hmem : ali L (0, 0) l ∈ strip δ := by
    obtain ⟨a, b⟩ := ali_im (L := L) ((0 : ℂ), (0 : ℂ)) l
    exact ⟨by rw [a]; simpa using hδ, by rw [b]; simpa using hδ⟩
  have hKd : DifferentiableAt ℂ K (ali L (0, 0) l) := (hK.diff _ hmem).differentiableAt ((isOpen_strip δ).mem_nhds hmem)
  have hal : DifferentiableAt ℂ (fun t : ℂ => ali L (t * u1, t * u2) l) 0 := by unfold ali; fun_prop
  have hKc : DifferentiableAt ℂ (fun t : ℂ => K (ali L (t * u1, t * u2) l)) 0 :=
    DifferentiableAt.comp (0 : ℂ) (by rw [hw0]; exact hKd) hal
  -- the step along the line
  have hstep : HasDerivAt (fun t : ℂ => stepZ prof L K (t * u1, t * u2)) 0 0 := by
    refine hasDerivAt_even ?_ fun t => ?_
    · have h1 : ((0 : ℂ) * u1, (0 : ℂ) * u2) ∈ strip δ := ⟨by simpa using hδ, by simpa using hδ⟩
      exact DifferentiableAt.comp (0 : ℂ) (f := fun t : ℂ => (t * u1, t * u2)) ((hS.diff _ h1).differentiableAt ((isOpen_strip δ).mem_nhds h1))
        (by fun_prop)
    · rw [neg_mul, neg_mul, hS.even1 (t * u1, -(t * u2)), hS.even2 (t * u1, t * u2)]
  have hs0 : stepZ prof L K ((0 : ℂ) * u1, (0 : ℂ) * u2) = 0 := by simpa using (H.step_zero hδ hK).1
  let v : ℂ → ℂ := fun t => Complex.exp (Complex.I * ((ali L (t * u1, t * u2) l).1 * x.1 + (ali L (t * u1, t * u2) l).2 * x.2)) *
    (tZ prof L (ali L (t * u1, t * u2) l).1 * tZ prof L (ali L (t * u1, t * u2) l).2) / K (ali L (t * u1, t * u2) l)
  have hv : DifferentiableAt ℂ v 0 := by
    have t1 : DifferentiableAt ℂ (fun t : ℂ => tZ prof L (ali L (t * u1, t * u2) l).1) 0 := (tZ_diff _).comp (0 : ℂ) hal.fst
    have t2 : DifferentiableAt ℂ (fun t : ℂ => tZ prof L (ali L (t * u1, t * u2) l).2) 0 := (tZ_diff _).comp (0 : ℂ) hal.snd
    have t3 : DifferentiableAt ℂ (fun t : ℂ => Complex.exp (Complex.I * ((ali L (t * u1, t * u2) l).1 * x.1 + (ali L (t * u1, t * u2) l).2 * x.2))) 0 := by
      unfold ali; fun_prop
    exact (t3.mul (t1.mul t2)).div hKc (by rw [hw0]; exact hne)
  have heq : termT prof L K x u1 u2 l =ᶠ[nhds 0] fun t => stepZ prof L K (t * u1, t * u2) * v t := by
    have h1 : ∀ᶠ t in nhds (0 : ℂ), K (ali L (t * u1, t * u2) l) ≠ 0 := hKc.continuousAt.eventually_ne (by rw [hw0]; exact hne)
    filter_upwards [h1] with t ht
    have h2 : stepZ prof L K ((L : ℂ) * (ali L (t * u1, t * u2) l).1, (L : ℂ) * (ali L (t * u1, t * u2) l).2) = stepZ prof L K (t * u1, t * u2) := by
      have h := per_int hS.per1 hS.per2 l.1 l.2 (t * u1, t * u2)
      rw [← h]; congr 1
      ext <;> simp only [ali] <;> push_cast <;> field_simp
    simp only [termT, v]
    rw [ratZ, ite_eq_right ht, h2]; ring
  constructor
  · rw [heq.eq_of_nhds, hs0, zero_mul]
  · have h3 := hstep.mul hv.hasDerivAt
    rw [hs0, zero_mul, zero_mul, add_zero] at h3
    exact h3.congr_of_eventuallyEq heq

include H hK hδ in
lemma termT_zero (x : LatticeSite) (u1 u2 : ℂ) : termT prof L K x u1 u2 (0, 0) 0 = (L : ℂ) ^ 2 ∧
    HasDerivAt (termT prof L K x u1 u2 (0, 0)) (Complex.I * ((u1 * x.1 + u2 * x.2 - (u1 + u2) * blockCenterOffset L) / L) * (L : ℂ) ^ 2) 0 := by
  have hL0 := H.L0
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast H.Lne
  let κ : ℂ := (u1 * x.1 + u2 * x.2 - (u1 + u2) * blockCenterOffset L) / L
  let R : ℂ → ℂ := fun t => bZ prof L (t * u1 / L) * bZ prof L (t * u2 / L) * ratZ prof L K (t * u1 / L, t * u2 / L)
  have e : termT prof L K x u1 u2 (0, 0) = fun t => Complex.exp (Complex.I * κ * t) * R t := by
    funext t
    simp only [termT, ali_zero, dv, R, tZ_eq]
    have h1 : Complex.exp (Complex.I * κ * t) = Complex.exp (Complex.I * (t * u1 / L * x.1 + t * u2 / L * x.2)) *
        (Complex.exp (-(Complex.I * (t * u1 / L) * blockCenterOffset L)) * Complex.exp (-(Complex.I * (t * u2 / L) * blockCenterOffset L))) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; simp only [κ]; field_simp; ring
    rw [h1]; ring
  have hR0 : R 0 = (L : ℂ) ^ 2 := by
    simp only [R, zero_mul, zero_div]
    rw [bZ_zero H.ten, (H.step_zero hδ hK).2]; ring
  have hR : HasDerivAt R 0 0 := by
    refine hasDerivAt_even ?_ fun t => ?_
    · have h1 : ((0 : ℂ) * u1 / L, (0 : ℂ) * u2 / L) ∈ strip (δ / L) := by
        have : 0 < δ / L := by positivity
        exact ⟨by simpa using this, by simpa using this⟩
      have h2 := ((H.rat _ hK).1 _ h1).differentiableAt ((isOpen_strip _).mem_nhds h1)
      have t1 : DifferentiableAt ℂ (fun t : ℂ => bZ prof L (t * u1 / L)) 0 := (bZ_differentiable _).comp (0 : ℂ) (by fun_prop)
      have t2 : DifferentiableAt ℂ (fun t : ℂ => bZ prof L (t * u2 / L)) 0 := (bZ_differentiable _).comp (0 : ℂ) (by fun_prop)
      exact (t1.mul t2).mul (DifferentiableAt.comp (0 : ℂ) (f := fun t : ℂ => (t * u1 / L, t * u2 / L)) h2 (by fun_prop))
    · simp only [R]
      rw [show -t * u1 / L = -(t * u1 / L) by ring, show -t * u2 / L = -(t * u2 / L) by ring, bZ_neg, bZ_neg,
        H.rat_even hK (t * u1 / L, t * u2 / L)]
  rw [e]
  constructor
  · simp [hR0]
  · have h1 : HasDerivAt (fun t : ℂ => Complex.exp (Complex.I * κ * t)) (Complex.I * κ) 0 := by
      have h2 := ((hasDerivAt_id (0 : ℂ)).const_mul (Complex.I * κ)).cexp
      simpa using h2
    have h3 : HasDerivAt (fun t => Complex.exp (Complex.I * κ * t) * R t) (Complex.I * κ * R 0 + Complex.exp (Complex.I * κ * 0) * 0) 0 := h1.mul hR
    refine h3.congr_deriv ?_
    rw [hR0, mul_zero, add_zero]

variable (hπ : ∀ p : ℝ × ℝ, sym π p = tZ prof L p.1 * tZ prof L p.2 * ratZ prof L K (p.1, p.2)) {Cπ : ℝ} (hb : Pt (δ / 2 / L) Cπ π)

include H hπ in
/-- The symbol of the row of the conditional mean at the fine site `x`, along a line of momenta. -/
lemma sym_row (x : LatticeSite) (u1 u2 t : ℝ) :
    sym (dn L (sh x * π)) (t * u1, t * u2) = (1 / (L : ℂ) ^ 2) * ∑ l ∈ box L, termT prof L K x u1 u2 l t := by
  rw [sym_dn H.Lne]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [sym_mul, sym_sh, hπ, termT]
  simp only [ali]; push_cast; rfl

include H hπ hK hc hδ in
/-- Constants are reproduced. -/
lemma row_one (x : LatticeSite) : ∑' y, π (pos L y - x) = 1 := by
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast H.Lne
  have h1 := H.sym_row hπ x 0 0 0
  simp only [Complex.ofReal_zero] at h1
  rw [Finset.sum_eq_single (0, 0) (fun l hl hl0 => (H.termT_alias hδ hc hK x _ _ hl hl0).1)
    (fun h => absurd (mem_box_zero H.Lne) h), (H.termT_zero hδ hK x _ _).1] at h1
  have h2 : sym (dn L (sh x * π)) ((0 : ℝ) * 0, (0 : ℝ) * 0) = ((∑' y, π (pos L y - x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum, sym_eq]
    refine tsum_congr fun y => ?_
    rw [dn_apply H.Lne, sh_mul_apply]; simp [chr]
  rw [h2] at h1
  have h3 : (1 / (L : ℂ) ^ 2) * (L : ℂ) ^ 2 = 1 := by field_simp
  rw [h3] at h1
  exact_mod_cast h1

include H hπ hK hc hδ hb in
/-- Affine functions are reproduced. -/
lemma row_affine (x : LatticeSite) (u1 u2 : ℝ) (hu : u1 + u2 = 1) :
    (Summable fun y : LatticeSite => π (pos L y - x) * (u1 * y.1 + u2 * y.2)) ∧
      ∑' y : LatticeSite, π (pos L y - x) * (u1 * y.1 + u2 * y.2) = (u1 * x.1 + u2 * x.2 - blockCenterOffset L) / L := by
  have hL0 := H.L0
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast H.Lne
  have hCπ := hb.nonneg
  set f := dn L (sh x * π) with hf
  have hfy : ∀ y, f y = π (pos L y - x) := fun y => by rw [hf, dn_apply H.Lne, sh_mul_apply]
  set U : ℝ := |u1| + |u2| with hU
  have hU0 : 0 ≤ U := by positivity
  have hlin : ∀ y : LatticeSite, |u1 * y.1 + u2 * y.2| ≤ U * nrm y := fun y => by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, hU, nrm]
    nlinarith [abs_nonneg u1, abs_nonneg u2, abs_nonneg (y.1 : ℝ), abs_nonneg (y.2 : ℝ)]
  -- summability of the first moment
  let B : ℝ := Cπ * Real.exp (δ / 2 / L * nrm x) * (U * (4 / δ))
  have hB : ∀ y, |f y| * (U * nrm y) ≤ B * Real.exp (-(δ / 4 * nrm y)) := fun y => by
    have h1 := hb (pos L y - x)
    have h2 : Real.exp (-(δ / 2 / L * nrm (pos L y - x))) ≤ Real.exp (δ / 2 / L * nrm x) * Real.exp (-(δ / 2 * nrm y)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h3 : L * nrm y ≤ nrm (pos L y - x) + nrm x := by rw [← nrm_pos]; exact nrm_le_sub_add _ _
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ δ / 2 / L)
      have h5 : δ / 2 / L * (L * nrm y) = δ / 2 * nrm y := by field_simp
      linarith
    have h3 : nrm y * Real.exp (-(δ / 2 * nrm y)) ≤ 4 / δ * Real.exp (-(δ / 4 * nrm y)) := by
      have h4 : δ / 4 * nrm y ≤ Real.exp (δ / 4 * nrm y) := by linarith [Real.add_one_le_exp (δ / 4 * nrm y)]
      have h5 : Real.exp (-(δ / 2 * nrm y)) = Real.exp (-(δ / 4 * nrm y)) * Real.exp (-(δ / 4 * nrm y)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h6 : Real.exp (δ / 4 * nrm y) * Real.exp (-(δ / 4 * nrm y)) = 1 := by rw [← Real.exp_add]; simp
      have h7 : nrm y ≤ 4 / δ * Real.exp (δ / 4 * nrm y) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith
      calc nrm y * Real.exp (-(δ / 2 * nrm y)) ≤ 4 / δ * Real.exp (δ / 4 * nrm y) * Real.exp (-(δ / 2 * nrm y)) :=
            mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le
        _ = 4 / δ * (Real.exp (δ / 4 * nrm y) * Real.exp (-(δ / 4 * nrm y))) * Real.exp (-(δ / 4 * nrm y)) := by rw [h5]; ring
        _ = _ := by rw [h6, mul_one]
    rw [hfy]
    have hny := nrm_nonneg y
    calc _ ≤ Cπ * (Real.exp (δ / 2 / L * nrm x) * Real.exp (-(δ / 2 * nrm y))) * (U * nrm y) :=
          mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h2 hCπ)) (by positivity)
      _ = Cπ * Real.exp (δ / 2 / L * nrm x) * U * (nrm y * Real.exp (-(δ / 2 * nrm y))) := by ring
      _ ≤ Cπ * Real.exp (δ / 2 / L * nrm x) * U * (4 / δ * Real.exp (-(δ / 4 * nrm y))) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by simp only [B]; ring
  have hsum : Summable fun y => |f y| * (U * nrm y) :=
    Summable.of_nonneg_of_le (fun y => by have := nrm_nonneg y; positivity) hB ((summable_exp (by linarith : 0 < δ / 4)).1.mul_left B)
  have hs2 : Summable fun y : LatticeSite => f y * (u1 * y.1 + u2 * y.2) :=
    Summable.of_norm_bounded hsum fun y => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hlin y) (abs_nonneg _)
  -- the derivative of the series
  have d1 : HasDerivAt (fun t : ℝ => sym f (t * u1, t * u2)) (∑' y : LatticeSite, (f y : ℂ) * (Complex.I * ((u1 * y.1 + u2 * y.2 : ℝ) : ℂ))) 0 := by
    have h1 := hasDerivAt_tsum (𝕜 := ℝ) (g := fun (y : LatticeSite) (t : ℝ) => (f y : ℂ) * chr (t * u1, t * u2) y)
      (g' := fun (y : LatticeSite) (t : ℝ) => (f y : ℂ) * (chr (t * u1, t * u2) y * (Complex.I * ((u1 * y.1 + u2 * y.2 : ℝ) : ℂ)))) (y₀ := 0)
      hsum (fun y t => by
        have e : (fun t : ℝ => chr (t * u1, t * u2) y) = fun t : ℝ => Complex.exp (Complex.I * ((u1 * y.1 + u2 * y.2 : ℝ) : ℂ) * (t : ℂ)) := by
          funext t; rw [chr]; congr 1; push_cast; ring
        have h2 : HasDerivAt (fun s : ℂ => Complex.exp (Complex.I * ((u1 * y.1 + u2 * y.2 : ℝ) : ℂ) * s))
            (Complex.exp (Complex.I * ((u1 * y.1 + u2 * y.2 : ℝ) : ℂ) * (t : ℂ)) * (Complex.I * ((u1 * y.1 + u2 * y.2 : ℝ) : ℂ))) (t : ℂ) := by
          simpa using ((hasDerivAt_id (t : ℂ)).const_mul (Complex.I * ((u1 * y.1 + u2 * y.2 : ℝ) : ℂ))).cexp
        have h3 := h2.comp_ofReal.const_mul (f y : ℂ)
        have e2 : chr (t * u1, t * u2) y = Complex.exp (Complex.I * ((u1 * y.1 + u2 * y.2 : ℝ) : ℂ) * (t : ℂ)) := congrFun e t
        rw [← e2] at h3
        have e3 : (fun t : ℝ => (f y : ℂ) * chr (t * u1, t * u2) y) = fun t : ℝ => (f y : ℂ) * Complex.exp (Complex.I * ((u1 * y.1 + u2 * y.2 : ℝ) : ℂ) * (t : ℂ)) := by
          funext s; rw [congrFun e s]
        rw [e3]; exact h3)
      (fun y t => by
        rw [norm_mul, norm_mul, norm_mul, norm_chr, Complex.norm_I, one_mul, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hlin y) (abs_nonneg _))
      (summable_sym f _) 0
    simp only [zero_mul] at h1
    have e4 : ∀ y, chr ((0 : ℝ), (0 : ℝ)) y = 1 := fun y => by simp [chr]
    simp only [e4, one_mul] at h1
    exact h1
  -- the derivative of the sum over the aliases
  have d2 : HasDerivAt (fun t : ℝ => sym f (t * u1, t * u2)) (Complex.I * (((u1 * x.1 + u2 * x.2 - blockCenterOffset L) / L : ℝ) : ℂ)) 0 := by
    have h1 : HasDerivAt (fun t : ℂ => (1 / (L : ℂ) ^ 2) * ∑ l ∈ box L, termT prof L K x u1 u2 l t) ((1 / (L : ℂ) ^ 2) * ∑ l ∈ box L,
        if l = (0, 0) then Complex.I * ((u1 * x.1 + u2 * x.2 - (u1 + u2) * blockCenterOffset L) / L) * (L : ℂ) ^ 2 else 0) ((0 : ℝ) : ℂ) := by
      refine (HasDerivAt.fun_sum fun l hl => ?_).const_mul _
      rw [Complex.ofReal_zero]
      split_ifs with h
      · subst h; exact (H.termT_zero hδ hK x _ _).2
      · exact (H.termT_alias hδ hc hK x _ _ hl h).2
    rw [Finset.sum_ite_eq' (box L) (0, 0), ite_eq_left (mem_box_zero H.Lne)] at h1
    have h2 := h1.comp_ofReal
    have e : (fun t : ℝ => sym f (t * u1, t * u2)) = fun t : ℝ => (1 / (L : ℂ) ^ 2) * ∑ l ∈ box L, termT prof L K x u1 u2 l t :=
      funext fun t => H.sym_row hπ x u1 u2 t
    rw [e]
    refine h2.congr_deriv ?_
    have hu' : (u1 : ℂ) + u2 = 1 := by exact_mod_cast hu
    rw [hu']; push_cast; field_simp
  have h3 := d1.unique d2
  have h4 : ∑' y : LatticeSite, (f y : ℂ) * (Complex.I * ((u1 * y.1 + u2 * y.2 : ℝ) : ℂ)) =
      Complex.I * ((∑' y : LatticeSite, f y * (u1 * y.1 + u2 * y.2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum, ← tsum_mul_left]
    exact tsum_congr fun y => by push_cast; ring
  rw [h4] at h3
  have h5 : ∑' y : LatticeSite, f y * (u1 * y.1 + u2 * y.2) = (u1 * x.1 + u2 * x.2 - blockCenterOffset L) / L := by
    exact_mod_cast mul_left_cancel₀ Complex.I_ne_zero h3
  simp only [hfy] at hs2 h5
  exact ⟨hs2, h5⟩

end Affine

end Good

/-- **All precisions and conditional means.** -/
theorem exists_precision (prof : SmoothL5Profile1D) : ∃ K π, PrecData prof K π := by
  obtain ⟨δ, CZ, c, C4, hδ, hδ1, hCZ, hc, hC4, h0, hev⟩ := exists_step prof
  obtain ⟨Cp, hCp, hpi⟩ := exists_pi_kernel prof hδ hδ1
  have hgood : ∀ᶠ L : ℕ in atTop, Good prof δ CZ c C4 L := by
    filter_upwards [hev, eventually_ge_atTop 10, tendsto_natCast_atTop_atTop.eventually_ge_atTop C4] with L h1 h2 h3
    exact ⟨h2, h3, h1.1, h1.2.1, h1.2.2⟩
  have key : ∀ L : ℕ, ∃ K π : ℕ → BKer, K 0 = lap ∧ (Good prof δ CZ c C4 L →
      (∀ h (p : ℝ × ℝ), sym (K h) p = KZ prof L h (p.1, p.2)) ∧ HBd (1 / (L : ℝ)) (δ / 4) ((96 + 1024 * CZ) * expSum (δ / 4)) K ∧
      (∀ h (p : ℝ × ℝ), sym (π h) p = tZ prof L p.1 * tZ prof L p.2 * ratZ prof L (KZ prof L h) (p.1, p.2)) ∧
      HSm L 3 0 (δ / 2) (Cp * C4 * (1 + CZ)) π) := fun L => by
    by_cases H : Good prof δ CZ c C4 L
    · obtain ⟨K, hK, hKb⟩ := H.K_kernels h0 hδ hδ1 hCZ hC4
      obtain ⟨π, hπ, hπb⟩ := H.pi_kernels h0 hδ hδ1 hCZ hC4 hCp (hpi L H.ten)
      exact ⟨K, π, sym_ext fun p => by rw [hK, sym_lap]; exact lapZ_ofReal p, fun _ => ⟨hK, hKb, hπ, hπb⟩⟩
    · exact ⟨fun _ => lap, fun _ => 0, rfl, fun h => absurd h H⟩
  choose K π hK0 hall using key
  refine ⟨K, π, {
    K_zero := hK0
    K_star := ?_
    K_even := ?_
    K_ub := ⟨δ / 4, by linarith, _, hgood.mono fun L H => (hall L H).2.1⟩
    K_lower := ⟨c, hc, ?_⟩
    K_near := ⟨CZ, ?_⟩
    K_pi := ?_
    Q_pi := ?_
    pi_us := ⟨δ / 2, by linarith, _, hgood.mono fun L H => (hall L H).2.2.2⟩
    pi_one := ?_
    pi_aff1 := ?_
    pi_aff2 := ?_ }⟩
  · filter_upwards [hgood] with L H h
    refine sym_ext fun p => ?_
    obtain ⟨k, hk, _⟩ := Good.K_real hc (H.cls h0 h) p
    rw [sym_star, (hall L H).1, hk, Complex.conj_ofReal]
  · filter_upwards [hgood] with L H h x
    have h1 : refl1 (K L h) = K L h := sym_ext fun p => by
      rw [sym_refl1, (hall L H).1, (hall L H).1]
      have := (H.cls h0 h).even1 ((p.1 : ℂ), (p.2 : ℂ))
      push_cast; exact this
    exact congrArg (fun f : BKer => f x) h1
  · filter_upwards [hgood] with L H h p
    rw [(hall L H).1]; exact (H.cls h0 h).lower p
  · filter_upwards [hgood] with L H h p
    have h1 := (H.cls h0 h).near ((p.1 : ℂ), (p.2 : ℂ)) ⟨by simpa using hδ, by simpa using hδ⟩
    rw [lapZ_ofReal, rr_ofReal] at h1
    rw [(hall L H).1]; exact h1
  · filter_upwards [hgood] with L H h
    refine sym_ext fun p => ?_
    have h1 := H.K_mul_rat (K := KZ prof L h) ((p.1 : ℂ), (p.2 : ℂ))
    rw [sym_mul, sym_mul, sym_up H.Lne, sym_star_bk H.ten, (hall L H).1, (hall L H).2.2.1, (hall L H).1, mul_left_comm, h1]
    push_cast; rfl
  · filter_upwards [hgood] with L H h
    refine sym_ext fun p => ?_
    have h1 := H.QP_sym hδ hc (H.cls h0 h) p
    rw [sym_sub, sym_one, sym_dn H.Lne, (hall L H).1]
    refine Eq.trans ?_ h1
    congr 2
    refine Finset.sum_congr rfl fun l _ => ?_
    have h2 := sym_bk_mul (prof := prof) H.ten ((p.1 + 2 * Real.pi * l.1) / L, (p.2 + 2 * Real.pi * l.2) / L)
    rw [sym_star_bk H.ten] at h2
    have e : ali L ((p.1 : ℂ), (p.2 : ℂ)) l = ((((p.1 + 2 * Real.pi * l.1) / L : ℝ) : ℂ), (((p.2 + 2 * Real.pi * l.2) / L : ℝ) : ℂ)) := by
      simp [ali]
    rw [sym_mul, (hall L H).2.2.1, ← mul_assoc, h2, e]
  · filter_upwards [hgood] with L H h x
    exact H.row_one hδ hc (H.cls h0 h) ((hall L H).2.2.1 h) x
  · filter_upwards [hgood] with L H h x
    have hL0 := H.L0
    have h1 := H.row_one hδ hc (H.cls h0 h) ((hall L H).2.2.1 h) x
    obtain ⟨h2, h3⟩ := H.row_affine hδ hc (H.cls h0 h) ((hall L H).2.2.1 h) ((hall L H).2.2.2.1 h).pt x 1 0 (by norm_num)
    have h4 : Summable fun y => π L h (pos L y - x) := by
      by_contra h5
      rw [tsum_eq_zero_of_not_summable h5] at h1; norm_num at h1
    simp only [one_mul, zero_mul, add_zero] at h2 h3
    calc _ = ∑' y : LatticeSite, ((L : ℝ) * (π L h (pos L y - x) * (y.1 : ℝ)) + π L h (pos L y - x) * blockCenterOffset L) :=
          tsum_congr fun y => by ring
      _ = _ := by rw [(h2.mul_left _).tsum_add (h4.mul_right _), tsum_mul_left, tsum_mul_right, h1, h3]; field_simp; ring
  · filter_upwards [hgood] with L H h x
    have hL0 := H.L0
    have h1 := H.row_one hδ hc (H.cls h0 h) ((hall L H).2.2.1 h) x
    obtain ⟨h2, h3⟩ := H.row_affine hδ hc (H.cls h0 h) ((hall L H).2.2.1 h) ((hall L H).2.2.2.1 h).pt x 0 1 (by norm_num)
    have h4 : Summable fun y => π L h (pos L y - x) := by
      by_contra h5
      rw [tsum_eq_zero_of_not_summable h5] at h1; norm_num at h1
    simp only [one_mul, zero_mul, zero_add] at h2 h3
    calc _ = ∑' y : LatticeSite, ((L : ℝ) * (π L h (pos L y - x) * (y.2 : ℝ)) + π L h (pos L y - x) * blockCenterOffset L) :=
          tsum_congr fun y => by ring
      _ = _ := by rw [(h2.mul_left _).tsum_add (h4.mul_right _), tsum_mul_left, tsum_mul_right, h1, h3]; field_simp; ring

end BKer

end PCMMassGap
