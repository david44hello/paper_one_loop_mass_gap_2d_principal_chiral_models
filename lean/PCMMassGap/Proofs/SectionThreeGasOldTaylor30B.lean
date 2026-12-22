-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasOldCalc30B
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib

/-!
# Section 3, the gas of one step: Taylor expansion of an old error

`[SharpO4, p. 53]`. A function `g` vanishes at `0` with its first derivative, and its second derivative at `0`
vanishes on the affine fields. Along a family `ℓ₀ + ∑ θ_i ℓ_i + e(θ)`, with all `ℓ` of size `u` and within `v` of the
affine fields, the value and eight derivatives are at most a constant times `N (u³ + u v + η)`, where `η` bounds the
remainder `e` with its derivatives.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators ContDiff Topology
open Classical

section Taylor

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set F} {g : F → ℝ} {N : ℝ}

lemma old_norm_one {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : F → G) (a : F) :
    ‖iteratedFDeriv ℝ 1 f a‖ = ‖fderiv ℝ f a‖ := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero]

/-- The quadratic part of `g` at `0`. -/
noncomputable def oldQuad (g : F → ℝ) (a : F) : ℝ := (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ g) 0 a a

lemma old_quad_fderiv (hs : ∀ a b, fderiv ℝ (fderiv ℝ g) 0 a b = fderiv ℝ (fderiv ℝ g) 0 b a) :
    fderiv ℝ (oldQuad g) = fun a => fderiv ℝ (fderiv ℝ g) 0 a := by
  funext a
  set B := fderiv ℝ (fderiv ℝ g) 0 with hB
  have h1 : HasFDerivAt (fun a => B a a) (B.precompR F a (ContinuousLinearMap.id ℝ F) +
      B.precompL F (ContinuousLinearMap.id ℝ F) a) a :=
    B.hasFDerivAt_of_bilinear (hasFDerivAt_id a) (hasFDerivAt_id a)
  have h2 := h1.const_mul (1 / 2 : ℝ)
  refine (HasFDerivAt.fderiv h2).trans ?_
  ext b
  change (1 / 2 : ℝ) * (B a b + B b a) = B a b
  rw [hs b a]; ring

lemma old_quad_contDiff (g : F → ℝ) : ContDiff ℝ 8 (oldQuad g) :=
  contDiff_const.mul ((fderiv ℝ (fderiv ℝ g) 0).isBoundedBilinearMap.contDiff.comp (contDiff_id.prodMk contDiff_id))

/-- The remainder after the quadratic part vanishes at `0` to third order. -/
theorem old_cubic (hU : IsOpen U) (hc : Convex ℝ U) (h0U : (0 : F) ∈ U) (hg : ∀ a ∈ U, ContDiffAt ℝ 8 g a)
    (hN : ∀ a ∈ U, ∀ i : ℕ, i ≤ 8 → ‖iteratedFDeriv ℝ i g a‖ ≤ N) (h0 : g 0 = 0) (h1 : fderiv ℝ g 0 = 0) :
    (∀ a ∈ U, ContDiffAt ℝ 8 (fun a => g a - oldQuad g a) a) ∧
    ∀ a ∈ U, |g a - oldQuad g a| ≤ N * ‖a‖ ^ 3 ∧ ‖iteratedFDeriv ℝ 1 (fun a => g a - oldQuad g a) a‖ ≤ N * ‖a‖ ^ 2 ∧
      ‖iteratedFDeriv ℝ 2 (fun a => g a - oldQuad g a) a‖ ≤ N * ‖a‖ ∧
      ∀ i : ℕ, 3 ≤ i → i ≤ 8 → ‖iteratedFDeriv ℝ i (fun a => g a - oldQuad g a) a‖ ≤ N := by
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN 0 h0U 0 (Nat.zero_le _))
  have hsymm : ∀ a b, fderiv ℝ (fderiv ℝ g) 0 a b = fderiv ℝ (fderiv ℝ g) 0 b a := fun a b =>
    ((hg 0 h0U).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; norm_num)).eq a b
  set B := fderiv ℝ (fderiv ℝ g) 0 with hB
  have hq := old_quad_fderiv hsymm
  have hk : ∀ a ∈ U, ContDiffAt ℝ 8 (fun a => g a - oldQuad g a) a := fun a ha =>
    (hg a ha).sub (old_quad_contDiff g).contDiffAt
  have hgd : ∀ a ∈ U, DifferentiableAt ℝ g a := fun a ha => (hg a ha).differentiableAt (by norm_num)
  have hqd : ∀ a, DifferentiableAt ℝ (oldQuad g) a := fun a =>
    (old_quad_contDiff g).contDiffAt.differentiableAt (by norm_num)
  have hd1 : ∀ a ∈ U, fderiv ℝ (fun a => g a - oldQuad g a) a = fderiv ℝ g a - B a := fun a ha => by
    rw [fderiv_fun_sub (hgd a ha) (hqd a), hq]
  have hd1e : ∀ a ∈ U, fderiv ℝ (fun a => g a - oldQuad g a) =ᶠ[𝓝 a] fun a => fderiv ℝ g a - B a :=
    fun a ha => Filter.eventuallyEq_of_mem (hU.mem_nhds ha) hd1
  have hfd : ∀ a ∈ U, ContDiffAt ℝ 7 (fderiv ℝ g) a := fun a ha => (hg a ha).fderiv_right (by norm_num)
  have hd2 : ∀ a ∈ U, fderiv ℝ (fderiv ℝ (fun a => g a - oldQuad g a)) a = fderiv ℝ (fderiv ℝ g) a - B :=
    fun a ha => by
      rw [(hd1e a ha).fderiv_eq, fderiv_fun_sub ((hfd a ha).differentiableAt (by norm_num)) B.differentiableAt]
      exact congrArg _ B.fderiv
  have hd2e : ∀ a ∈ U, fderiv ℝ (fderiv ℝ (fun a => g a - oldQuad g a)) =ᶠ[𝓝 a]
      fun a => fderiv ℝ (fderiv ℝ g) a - B := fun a ha => Filter.eventuallyEq_of_mem (hU.mem_nhds ha) hd2
  have hffd : ∀ a ∈ U, ContDiffAt ℝ 6 (fderiv ℝ (fderiv ℝ g)) a := fun a ha => (hfd a ha).fderiv_right (by norm_num)
  -- orders at least three
  have h3 : ∀ a ∈ U, ∀ i : ℕ, 3 ≤ i → i ≤ 8 → ‖iteratedFDeriv ℝ i (fun a => g a - oldQuad g a) a‖ ≤ N := by
    intro a ha i hi3 hi8
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 + 1 := ⟨i - 2, by omega⟩
    have hn : ((n : ℕ) : WithTop ℕ∞) ≤ 6 := by exact_mod_cast (by omega : n ≤ 6)
    rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, ((hd2e a ha).iteratedFDeriv ℝ n).eq_of_nhds]
    have h4 := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := n) (f := fderiv ℝ (fderiv ℝ g)) (g := fun _ => B) (x := a)
      ((hffd a ha).of_le hn) contDiffAt_const
    change ‖iteratedFDeriv ℝ n (fderiv ℝ (fderiv ℝ g) - fun _ => B) a‖ ≤ N
    rw [h4, iteratedFDeriv_const_of_ne (by omega : n ≠ 0), Pi.zero_apply, sub_zero, norm_iteratedFDeriv_fderiv,
      norm_iteratedFDeriv_fderiv]
    exact hN a ha _ hi8
  -- order two
  have h2 : ∀ a ∈ U, ‖fderiv ℝ (fderiv ℝ (fun a => g a - oldQuad g a)) a‖ ≤ N * ‖a‖ := by
    intro a ha
    have h4 := hc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ (fderiv ℝ g)) (C := N)
      (fun y hy => (hffd y hy).differentiableAt (by norm_num)) (fun y hy => by
        rw [← old_norm_one, norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
        exact hN y hy _ (by norm_num)) h0U ha
    rw [hd2 a ha]
    rwa [sub_zero] at h4
  -- the segment from `0`
  have hseg : ∀ a ∈ U, segment ℝ 0 a ⊆ U := fun a ha => hc.segment_subset h0U ha
  have hsegn : ∀ a : F, ∀ y ∈ segment ℝ (0 : F) a, ‖y‖ ≤ ‖a‖ := by
    rintro a y ⟨s, t, hs, ht, hst, rfl⟩
    rw [smul_zero, zero_add, norm_smul, Real.norm_of_nonneg ht]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have hk1 : ∀ a ∈ U, ‖fderiv ℝ (fun a => g a - oldQuad g a) a‖ ≤ N * ‖a‖ ^ 2 := by
    intro a ha
    have h4 := (convex_segment (0 : F) a).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fderiv ℝ (fun a => g a - oldQuad g a)) (C := N * ‖a‖)
      (fun y hy => ((hk y (hseg a ha hy)).fderiv_right (m := 7) (by norm_num)).differentiableAt (by norm_num))
      (fun y hy => (h2 y (hseg a ha hy)).trans (mul_le_mul_of_nonneg_left (hsegn a y hy) hN0))
      (left_mem_segment ℝ 0 a) (right_mem_segment ℝ 0 a)
    rw [hd1 0 h0U, h1, map_zero, sub_zero, sub_zero, sub_zero] at h4
    calc _ ≤ N * ‖a‖ * ‖a‖ := h4
      _ = _ := by ring
  refine ⟨hk, fun a ha => ⟨?_, ?_, ?_, h3 a ha⟩⟩
  · have h4 := (convex_segment (0 : F) a).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fun a => g a - oldQuad g a) (C := N * ‖a‖ ^ 2)
      (fun y hy => (hk y (hseg a ha hy)).differentiableAt (by norm_num))
      (fun y hy => (hk1 y (hseg a ha hy)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hsegn a y hy) 2) hN0))
      (left_mem_segment ℝ 0 a) (right_mem_segment ℝ 0 a)
    have h5 : oldQuad g 0 = 0 := by unfold oldQuad; simp
    rw [h0, h5, sub_zero, sub_zero, sub_zero, Real.norm_eq_abs] at h4
    calc _ ≤ N * ‖a‖ ^ 2 * ‖a‖ := h4
      _ = _ := by ring
  · rw [old_norm_one]; exact hk1 a ha
  · rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv,
      norm_iteratedFDeriv_zero]
    exact h2 a ha

/-- Constant of `old_taylor`. -/
noncomputable def oldTaylorC : ℝ := (8 : ℕ).factorial * 16 ^ 5 * 4096 + 2 ^ 20

lemma one_le_oldTaylorC : 1 ≤ oldTaylorC := by
  unfold oldTaylorC
  have : (0 : ℝ) ≤ (8 : ℕ).factorial * 16 ^ 5 * 4096 := by positivity
  linarith [show (1 : ℝ) ≤ 2 ^ 20 by norm_num]

/-- **Taylor expansion along a nearly affine family.** -/
theorem old_taylor (hU : IsOpen U) (hc : Convex ℝ U) (h0U : (0 : F) ∈ U) (hg : ∀ a ∈ U, ContDiffAt ℝ 8 g a)
    (hN : ∀ a ∈ U, ∀ i : ℕ, i ≤ 8 → ‖iteratedFDeriv ℝ i g a‖ ≤ N) (h0 : g 0 = 0) (h1 : fderiv ℝ g 0 = 0)
    (A : Submodule ℝ F) (hA : ∀ b ∈ A, fderiv ℝ (fderiv ℝ g) 0 b b = 0) {r : ℕ} (hr : r ≤ 8) {ℓ₀ b₀ : F}
    {ℓ b : Fin r → F} {e : (Fin r → ℝ) → F} {u v η : ℝ} (hu1 : u ≤ 1) (hvu : v ≤ u) (hη : 0 < η)
    (hη1 : η ≤ 1) (hℓ₀ : ‖ℓ₀‖ ≤ u) (hℓ : ∀ i, ‖ℓ i‖ ≤ u) (hb₀ : b₀ ∈ A) (hb : ∀ i, b i ∈ A)
    (hd₀ : ‖ℓ₀ - b₀‖ ≤ v) (hd : ∀ i, ‖ℓ i - b i‖ ≤ v) (he : OldSm e 0 η) (hmem : ℓ₀ + e 0 ∈ U) :
    OldSm (fun θ : Fin r → ℝ => g (ℓ₀ + ∑ i, θ i • ℓ i + e θ)) 0 (oldTaylorC * (N * (u ^ 3 + u * v + η))) := by
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN 0 h0U 0 (Nat.zero_le _))
  have hu0 : 0 ≤ u := (norm_nonneg _).trans hℓ₀
  have hv0 : 0 ≤ v := (norm_nonneg _).trans hd₀
  obtain ⟨hk, hkb⟩ := old_cubic hU hc h0U hg hN h0 h1
  set h : (Fin r → ℝ) → F := fun θ => ℓ₀ + ∑ i, θ i • ℓ i + e θ with hh
  have haff := old_sm_affine hr ℓ₀ ℓ hℓ₀ hℓ
  have hh0 : h 0 = ℓ₀ + e 0 := by simp [hh]
  have hhs : OldSm h 0 (9 * u + η) := haff.add he
  have hh0U : h 0 ∈ U := by rw [hh0]; exact hmem
  have hn0 : ‖h 0‖ ≤ 9 * u + η := hhs.norm_le
  set S := 9 * u + η with hS
  have hSpos : 0 < S := by positivity
  have hS16 : S ≤ 16 := by linarith
  -- the cubic part
  have hcub : OldSm (fun θ => g (h θ) - oldQuad g (h θ)) 0 ((8 : ℕ).factorial * (16 ^ 5 * (N * S ^ 3))) := by
    refine old_sm_comp_scaled (Ψ := fun a => g a - oldQuad g a) hSpos hhs (hk _ hh0U) fun j hj => ?_
    obtain ⟨k0, k1, k2, k3⟩ := hkb _ hh0U
    have hNS : 0 ≤ N * S ^ 3 := by positivity
    have hge : N * S ^ 3 ≤ 16 ^ 5 * (N * S ^ 3) := le_mul_of_one_le_left hNS (by norm_num)
    rcases Nat.lt_or_ge j 3 with hj3 | hj3
    · refine le_trans ?_ hge
      interval_cases j
      · rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
        exact k0.trans (by gcongr)
      · calc S ^ 1 * _ ≤ S ^ 1 * (N * S ^ 2) := by
              refine mul_le_mul_of_nonneg_left (k1.trans ?_) (by positivity)
              gcongr
          _ = _ := by ring
      · calc S ^ 2 * _ ≤ S ^ 2 * (N * S) := by
              refine mul_le_mul_of_nonneg_left (k2.trans ?_) (by positivity)
              gcongr
          _ = _ := by ring
    · obtain ⟨n, rfl⟩ : ∃ n, j = 3 + n := ⟨j - 3, by omega⟩
      have h4 : S ^ n ≤ 16 ^ 5 := (pow_le_pow_left₀ hSpos.le hS16 n).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
      calc S ^ (3 + n) * _ ≤ S ^ (3 + n) * N := mul_le_mul_of_nonneg_left (k3 _ hj3 hj) (by positivity)
        _ = S ^ n * (N * S ^ 3) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h4 hNS
  -- the quadratic part
  set B := fderiv ℝ (fderiv ℝ g) 0 with hB
  have hBn : ‖B‖ ≤ N := by
    have h4 := hN 0 h0U 2 (by norm_num)
    rwa [show (2 : ℕ) = 0 + 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv,
      norm_iteratedFDeriv_zero] at h4
  let L : (Fin r → ℝ) → F := fun θ => ℓ₀ + ∑ i, θ i • ℓ i
  let b' : (Fin r → ℝ) → F := fun θ => b₀ + ∑ i, θ i • b i
  let d : (Fin r → ℝ) → F := fun θ => (ℓ₀ - b₀) + ∑ i, θ i • (ℓ i - b i)
  have hbn : ∀ {x y : F}, ‖x‖ ≤ u → ‖x - y‖ ≤ v → ‖y‖ ≤ 2 * u := fun {x y} hx hxy => by
    have h4 := norm_sub_le x (x - y)
    rw [sub_sub_cancel] at h4
    linarith
  have hb's : OldSm b' 0 (9 * (2 * u)) := old_sm_affine hr b₀ b (hbn hℓ₀ hd₀) fun i => hbn (hℓ i) (hd i)
  have hds : OldSm d 0 (9 * v) := old_sm_affine hr _ _ hd₀ hd
  have hLs : OldSm L 0 (9 * u) := haff
  have hLd : ∀ θ, L θ = d θ + b' θ := fun θ => by
    simp only [L, d, b', smul_sub, Finset.sum_sub_distrib]; abel
  have hBb : ∀ θ, B (b' θ) (b' θ) = 0 := fun θ =>
    hA _ (A.add_mem hb₀ (A.sum_mem fun i _ => A.smul_mem _ (hb i)))
  have hexp : ∀ θ, oldQuad g (h θ) = (1 / 2 : ℝ) • ((B (d θ) (L θ) + B (b' θ) (d θ)) +
      ((B (L θ) (e θ) + B (e θ) (L θ)) + B (e θ) (e θ))) := by
    intro θ
    have h5 : h θ = L θ + e θ := rfl
    have h6 : B (L θ) (L θ) = B (d θ) (L θ) + B (b' θ) (d θ) := by
      conv_lhs => rw [show B (L θ) = B (d θ) + B (b' θ) by rw [hLd θ, map_add]]
      rw [_root_.add_apply]
      congr 1
      rw [hLd θ, map_add, hBb, add_zero]
    unfold oldQuad
    rw [← hB, h5, show B (L θ + e θ) = B (L θ) + B (e θ) from map_add B _ _, _root_.add_apply,
      map_add (B (L θ)) (L θ) (e θ), map_add (B (e θ)) (L θ) (e θ), h6, smul_eq_mul]
    ring
  have hterm : ∀ {f f' : (Fin r → ℝ) → F} {s s' : ℝ}, OldSm f 0 s → OldSm f' 0 s' →
      OldSm (fun θ => B (f θ) (f' θ)) 0 (N * (2 ^ 8 * (s * s'))) := fun {f f' s s'} hf hf' =>
    (hf.bilin B hf').mono (mul_le_mul_of_nonneg_right hBn
      (mul_nonneg (by positivity) (mul_nonneg hf.nonneg hf'.nonneg)))
  have hquad := (((hterm hds hLs).add (hterm hb's hds)).add
    (((hterm hLs he).add (hterm he hLs)).add (hterm he he))).smul (1 / 2 : ℝ)
  have hquad' : OldSm (fun θ => oldQuad g (h θ)) 0 (2 ^ 20 * (N * (u * v + η))) := by
    simp only [hexp]
    refine hquad.mono ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h7 : u * η ≤ η := mul_le_of_le_one_left hη.le hu1
    have h8 : η * η ≤ η := mul_le_of_le_one_left hη.le hη1
    have h9 : 0 ≤ u * v := mul_nonneg hu0 hv0
    calc _ = N * (2 ^ 7 * (243 * (u * v) + 18 * (u * η) + η * η)) := by ring
      _ ≤ N * (2 ^ 20 * (u * v + η)) := mul_le_mul_of_nonneg_left (by nlinarith) hN0
      _ = _ := by ring
  have hsum := hcub.add hquad'
  simp only [sub_add_cancel] at hsum
  refine hsum.mono ?_
  have hu3 : 0 ≤ u ^ 3 := by positivity
  have huv : 0 ≤ u * v := mul_nonneg hu0 hv0
  have h10 : S ^ 3 ≤ 4096 * (u ^ 3 + η) := by
    have h11 : η ^ 3 ≤ η := by
      calc η ^ 3 ≤ η ^ 1 := pow_le_pow_of_le_one hη.le hη1 (by norm_num)
        _ = η := pow_one η
    have h12 : S ^ 3 ≤ 4 * ((9 * u) ^ 3 + η ^ 3) := by
      have := add_pow_le (by positivity : 0 ≤ 9 * u) hη.le 3
      calc S ^ 3 ≤ 2 ^ (3 - 1) * ((9 * u) ^ 3 + η ^ 3) := this
        _ = _ := by norm_num
    nlinarith
  unfold oldTaylorC
  calc _ ≤ (8 : ℕ).factorial * (16 ^ 5 * (N * (4096 * (u ^ 3 + η)))) + 2 ^ 20 * (N * (u * v + η)) := by gcongr
    _ ≤ (8 : ℕ).factorial * (16 ^ 5 * (N * (4096 * (u ^ 3 + u * v + η)))) +
          2 ^ 20 * (N * (u ^ 3 + u * v + η)) := by gcongr <;> linarith
    _ = _ := by ring

end Taylor

end PCMMassGap
