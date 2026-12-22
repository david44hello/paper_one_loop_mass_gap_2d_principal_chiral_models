-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitGeom30B
import Mathlib

/-!
# Section 3, the canonical orbit: kernels of the connected expansion

`connFam L C V` is the polynomial in the coarse field that comes from the connected contraction of an
anchored vertex `V 0` with translates of the vertices `V 1, ..., V r`, summed over all translations of
`ℤ²`. Its weighted norm is finite if the pair values decay exponentially in coarse units
(`connFam_normLe`). The constants do not depend on the block size.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators

variable {d r : ℕ}

/-- The shifts of the clusters. The anchored cluster is not shifted. -/
def shifts (O : Fin r → LatticeSite) : Fin (r + 1) → LatticeSite := Fin.cons 0 O

@[simp] lemma shifts_zero (O : Fin r → LatticeSite) : shifts O 0 = 0 := rfl
@[simp] lemma shifts_succ (O : Fin r → LatticeSite) (t : Fin r) : shifts O t.succ = O t := rfl

/-- The fine letters of the clusters, shifted. -/
def fLists (L : ℕ) (l : Fin (r + 1) → List (Leg d)) (O : Fin r → LatticeSite) (t : Fin (r + 1)) :
    List (FLeg d) := (fPart (l t)).map (shF L (shifts O t))

/-- The coarse letters of all clusters, shifted. -/
def cList (l : Fin (r + 1) → List (Leg d)) (O : Fin r → LatticeSite) : List (CLeg d) :=
  (List.ofFn fun t => (cPart (l t)).map (shC (shifts O t))).flatten

/-- The connected contraction of an anchored vertex with all translates of the other vertices. -/
noncomputable def connFam (L : ℕ) (C : FLeg d → FLeg d → RPair) (V : Fin (r + 1) → Fam (Leg d)) :
    Fam (CLeg d) where
  ι := (∀ t, (V t).ι) × (Fin r → LatticeSite)
  a p := (∏ t, (V t).a (p.1 t)) * conn C (fLists L (fun t => (V t).m (p.1 t)) p.2)
  m p := cList (fun t => (V t).m (p.1 t)) p.2

lemma mprod_flatten_ofFn {Λ : Type} (f : Λ → ℝ) {n : ℕ} (g : Fin n → List Λ) :
    mprod f (List.ofFn g).flatten = ∏ t, mprod f (g t) := by
  have h : ∀ K : List (List Λ), mprod f K.flatten = (K.map (mprod f)).prod := fun K => by
    induction K with
    | nil => simp
    | cons x K ih => rw [List.flatten_cons, mprod_append, ih, List.map_cons, List.prod_cons]
  rw [h, List.map_ofFn, List.prod_ofFn]
  rfl

lemma mprod_cList (f : CLeg d → ℝ) (l : Fin (r + 1) → List (Leg d)) (O : Fin r → LatticeSite) :
    mprod f (cList l O) = ∏ t, mprod (fun y => f (shC (shifts O t) y)) (cPart (l t)) := by
  unfold cList
  rw [mprod_flatten_ofFn]
  exact Finset.prod_congr rfl fun t _ => mprod_map f _ _

lemma sum_shifts (O : Fin r → LatticeSite) :
    ∑ t, latDist (shifts O t) 0 = ∑ t, latDist (O t) 0 := by
  rw [Fin.sum_univ_succ, shifts_zero, latDist_self_oc, zero_add]
  exact Finset.sum_congr rfl fun t _ => by rw [shifts_succ]

/-- The weight of the shifted coarse letters. -/
lemma mprod_cwt_cList_le {σ : ℝ} (hσ : 0 ≤ σ) {D : ℕ} {l : Fin (r + 1) → List (Leg d)}
    (hl : ∀ t, (l t).length ≤ D) (O : Fin r → LatticeSite) :
    mprod (cwt σ) (cList l O) ≤
      Real.exp (D * σ * ∑ t, latDist (O t) 0) * ∏ t, mprod (cwt σ) (cPart (l t)) := by
  rw [mprod_cList, ← sum_shifts, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  gcongr with t _
  · exact fun t _ => mprod_nonneg (fun y => (cwt_pos σ _).le) _
  have h1 := mprod_le_mprod (fun y => (cwt_pos σ (shC (shifts O t) y)).le)
    (cwt_shC_le hσ (shifts O t)) (cPart (l t))
  rw [mprod_smul] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (mprod_nonneg (fun y => (cwt_pos σ y).le) _))
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.mpr ?_
  have h2 : ((cPart (l t)).length : ℝ) ≤ D := by
    exact_mod_cast (by have := length_cPart_add_fPart (l t); have := hl t; omega :
      (cPart (l t)).length ≤ D)
  have h3 : 0 ≤ σ * latDist (shifts O t) 0 := mul_nonneg hσ (latDist_nonneg_oc _ _)
  calc _ ≤ (D : ℝ) * (σ * latDist (shifts O t) 0) := mul_le_mul_of_nonneg_right h2 h3
    _ = _ := by ring

lemma sum_length_fLists_le (L : ℕ) {D : ℕ} {l : Fin (r + 1) → List (Leg d)}
    (hl : ∀ t, (l t).length ≤ D) (O : Fin r → LatticeSite) :
    ∑ t, (fLists L l O t).length ≤ (r + 1) * D := by
  calc ∑ t, (fLists L l O t).length ≤ ∑ _t : Fin (r + 1), D := Finset.sum_le_sum fun t _ => by
        unfold fLists
        rw [List.length_map]
        have := length_cPart_add_fPart (l t)
        have := hl t
        omega
    _ = _ := by simp

/-- Letters of a shifted cluster stay near the center of the cluster. -/
lemma dist_fLists_le (L : ℕ) {l : Fin (r + 1) → List (Leg d)} {O : Fin r → LatticeSite}
    {t : Fin (r + 1)} {x : FLeg d} (hx : x ∈ fLists L l O t) :
    latDist x.1 (latScale L (shifts O t)) / L ≤ fRad L (l t) := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  refine le_trans (le_of_eq ?_) (le_fRad L hy)
  unfold shF
  have h := latDist_add_oc y.1 0 (latScale L (shifts O t))
  rw [show latAdd 0 (latScale L (shifts O t)) = latScale L (shifts O t) by simp [latAdd]] at h
  rw [h]

/-- Exponential decay of the connected coefficient in the shifts of the clusters. -/
theorem conn_shift_decay (r D : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    ∃ K' : ℝ, 1 ≤ K' ∧ ∀ {A ε : ℝ}, 0 ≤ A → 0 ≤ ε → ∀ {d L : ℕ} (δ : LatticeSite → LatticeSite → ℝ),
      (∀ a b, 0 ≤ δ a b) → (∀ a, δ a a = 0) → (∀ a b, δ a b = δ b a) →
      (∀ a b c, δ a c ≤ δ a b + δ b c) → (∀ a b, δ a b ≤ latDist a b / L) →
      ∀ C : FLeg d → FLeg d → RPair,
      (∀ x y, pairNorm A (C x y) ≤ K * Real.exp (-ε * δ x.1 y.1)) →
      ∀ (l : Fin (r + 1) → List (Leg d)) (O : Fin r → LatticeSite), (∀ t, (l t).length ≤ D) →
        (∀ t, δ (latScale L (O t)) 0 = latDist (O t) 0) →
        pairNorm A (conn C (fLists L l O)) ≤ K' * Real.exp (ε * ∑ t, fRad L (l t)) *
          Real.exp (-(ε / (r + 1) ^ 2) * ∑ t, latDist (O t) 0) := by
  obtain ⟨K', hK', h⟩ := conn_decay r ((r + 1) * D) hK
  refine ⟨K', hK', fun {A ε} hA hε {d L} δ h0 h1 h2 h3 h4 C hC l O hl hO => ?_⟩
  have h5 := h hA hε (fun x : FLeg d => x.1) δ h0 h1 h2 h3 C hC (fLists L l O)
    (fun t => latScale L (shifts O t)) (fun t => fRad L (l t)) (sum_length_fLists_le L hl O)
    (fun t => fRad_nonneg L _) fun t x hx => (h4 _ _).trans (dist_fLists_le L hx)
  refine h5.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  have h6 : ∀ t : Fin r, δ (latScale L (shifts O t.succ)) (latScale L (shifts O 0)) =
      latDist (O t) 0 := fun t => by
    rw [shifts_succ, shifts_zero, latScale_zero_oc]; exact hO t
  simp only [h6]
  have h7 : 0 ≤ ∑ t, latDist (O t) 0 := Finset.sum_nonneg fun t _ => latDist_nonneg_oc _ _
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    have h8 : ε / (r + 1) ^ 2 ≤ ε / r ^ 2 := by gcongr; linarith
    nlinarith

/-- **Norm of the connected kernels.** If the vertices have at most `D` letters and bounded norm at the rate
`τ`, and the pair values decay with the rate `ε ≤ τ` in coarse units, then the kernels of the
connected contraction are bounded at every rate `σ ≤ τ` with `D σ < ε / (r + 1)²`. -/
theorem connFam_normLe (r D : ℕ) {K β ε σ τ : ℝ} (hK : 1 ≤ K) (hε : 0 ≤ ε) (hσ : 0 ≤ σ)
    (hετ : ε ≤ τ) (hστ : σ ≤ τ) (hσε : D * σ < ε / (r + 1) ^ 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {A : ℝ}, 0 ≤ A → ∀ {d L : ℕ} [NeZero L] (C : FLeg d → FLeg d → RPair),
      (∀ x y, pairNorm A (C x y) ≤ K * Real.exp (-ε * (latDist x.1 y.1 / L))) →
      ∀ V : Fin (r + 1) → Fam (Leg d), (∀ t, (V t).NormLe A (lwt L τ 0) β) →
        (∀ t i, ((V t).m i).length ≤ D) → (connFam L C V).NormLe A (cwt σ) B := by
  obtain ⟨K', hK', h⟩ := conn_shift_decay r D hK
  set κ : ℝ := ε / (r + 1) ^ 2 - D * σ with hκ
  have hκ0 : 0 < κ := by rw [hκ]; linarith
  obtain ⟨G, hG, hGs⟩ := exists_lattice_exp_bound hκ0
  refine ⟨K' * (|β| ^ (r + 1) * G ^ r), by positivity, fun {A} hA {d L} _ C hC V hV hD S => ?_⟩
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hterm : ∀ p : (connFam L C V).ι,
      pairNorm A ((connFam L C V).a p) * mprod (cwt σ) ((connFam L C V).m p) ≤
      K' * ((∏ t, pairNorm A ((V t).a (p.1 t)) * mprod (lwt L τ 0) ((V t).m (p.1 t))) *
        ∏ t, Real.exp (-κ * latDist 0 (p.2 t))) := by
    rintro ⟨i, O⟩
    have e1 := h hA hε (d := d) (L := L) (fun a b => latDist a b / L)
      (fun a b => div_nonneg (latDist_nonneg_oc _ _) hL.le) (fun a => by rw [latDist_self_oc, zero_div])
      (fun a b => by rw [latDist_symm_oc]) (fun a b c => by
        rw [← add_div]; exact div_le_div_of_nonneg_right (latDist_triangle_oc a b c) hL.le)
      (fun _ _ => le_rfl) C hC (fun t => (V t).m (i t)) O (fun t => hD t (i t)) fun t => by
        have := latDist_scale_oc L (O t) 0
        rw [latScale_zero_oc] at this
        rw [this, mul_div_cancel_left₀ _ hL.ne']
    have e2 := mprod_cwt_cList_le hσ (fun t => hD t (i t)) O
    have e3 : ∀ t, Real.exp (ε * fRad L ((V t).m (i t))) * mprod (cwt σ) (cPart ((V t).m (i t))) ≤
        mprod (lwt L τ 0) ((V t).m (i t)) := fun t => by
      rw [mprod_eq_parts (lwt L τ 0), mprod_fine_lwt, mul_comm]
      refine mul_le_mul ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hετ (fRad_nonneg L _)))
        (Real.exp_pos _).le (mprod_nonneg (fun y => (lwt_pos L τ 0 _).le) _)
      refine mprod_le_mprod (fun y => (cwt_pos σ y).le) (fun y => ?_) _
      rw [lwt_inl]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hστ (latDist_nonneg_oc _ _))
    have ha : 0 ≤ ∏ t, pairNorm A ((V t).a (i t)) :=
      Finset.prod_nonneg fun t _ => pairNorm_nonneg hA _
    change pairNorm A ((∏ t, (V t).a (i t)) * conn C (fLists L (fun t => (V t).m (i t)) O)) *
      mprod (cwt σ) (cList (fun t => (V t).m (i t)) O) ≤ _
    calc _ ≤ ((∏ t, pairNorm A ((V t).a (i t))) *
            (K' * Real.exp (ε * ∑ t, fRad L ((V t).m (i t))) *
              Real.exp (-(ε / (r + 1) ^ 2) * ∑ t, latDist (O t) 0))) *
          (Real.exp (D * σ * ∑ t, latDist (O t) 0) *
            ∏ t, mprod (cwt σ) (cPart ((V t).m (i t)))) :=
          mul_le_mul ((pairNorm_mul_le hA _ _).trans (mul_le_mul (pairNorm_prod_le hA _ _) e1
            (pairNorm_nonneg hA _) ha)) e2 (mprod_nonneg (fun y => (cwt_pos σ y).le) _) (by positivity)
      _ = K' * ((∏ t, pairNorm A ((V t).a (i t)) *
            (Real.exp (ε * fRad L ((V t).m (i t))) * mprod (cwt σ) (cPart ((V t).m (i t))))) *
          ∏ t, Real.exp (-κ * latDist 0 (O t))) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Real.exp_sum, ← Real.exp_sum,
            ← Finset.mul_sum, ← Finset.mul_sum]
          have e4 : Real.exp (-κ * ∑ t, latDist 0 (O t)) =
              Real.exp (-(ε / (r + 1) ^ 2) * ∑ t, latDist (O t) 0) *
                Real.exp (D * σ * ∑ t, latDist (O t) 0) := by
            rw [← Real.exp_add]; congr 1
            simp only [latDist_symm_oc 0]
            rw [hκ]; ring
          rw [e4]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_
            (Finset.prod_nonneg fun t _ => (Real.exp_pos _).le)) (by linarith)
          gcongr with t _
          · exact fun t _ => mul_nonneg (pairNorm_nonneg hA _) (mul_nonneg (Real.exp_pos _).le
              (mprod_nonneg (fun y => (cwt_pos σ y).le) _))
          · exact pairNorm_nonneg hA _
          · exact e3 t
  refine (Finset.sum_le_sum fun p _ => hterm p).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  refine sum_prod_le_of_le
    (f := fun i : ∀ t, (V t).ι => ∏ t, pairNorm A ((V t).a (i t)) * mprod (lwt L τ 0) ((V t).m (i t)))
    (g := fun O : Fin r → LatticeSite => ∏ t, Real.exp (-κ * latDist 0 (O t)))
    (fun i => Finset.prod_nonneg fun t _ => mul_nonneg (pairNorm_nonneg hA _)
      (mprod_nonneg (fun y => (lwt_pos L τ 0 y).le) _))
    (fun O => Finset.prod_nonneg fun t _ => (Real.exp_pos _).le) (fun S' => ?_) (fun S' => ?_) S
  · refine (sum_pi_le_of_le (f := fun t i => pairNorm A ((V t).a i) * mprod (lwt L τ 0) ((V t).m i))
      (fun t i => mul_nonneg (pairNorm_nonneg hA _) (mprod_nonneg (fun y => (lwt_pos L τ 0 y).le) _))
      (b := fun _ => |β|) (fun t S'' => (hV t S'').trans (le_abs_self β)) S').trans (by simp)
  · exact (sum_pi_le_of_le (f := fun (_ : Fin r) (y : LatticeSite) => Real.exp (-κ * latDist 0 y))
      (fun _ _ => (Real.exp_pos _).le) (b := fun _ => G) (fun _ S'' => hGs 0 S'') S').trans (by simp)

end PCMMassGap
