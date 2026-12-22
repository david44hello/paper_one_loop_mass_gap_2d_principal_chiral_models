-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.BlockOpsAlg

/-!
# Block operators, part 6: from the kernel ring to `ScalarBlockOperatorFamily`

`RingFam` collects, for one block size, the operators of all depths as elements of the kernel ring, their identities as identities of the ring,
and their bounds in the classes of part 2. `RingFam.toFamily` rewrites this in the form of `ScalarBlockOperatorFamily`: products become sums
over the lattice, and pointwise decay becomes row and column sums at half the rate.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Filter

namespace BKer

/-! ### Products as sums over the lattice -/

lemma tsum_mul_row (f g : BKer) (x y : LatticeSite) : ∑' z, f (z - x) * g (y - z) = (f * g) (y - x) := by
  rw [mul_apply, ← (Equiv.addRight x).tsum_eq]
  exact tsum_congr fun z => by simp only [Equiv.coe_addRight]; rw [show z + x - x = z by abel, show y - (z + x) = y - x - z by abel]

lemma summable_mul_row (f g : BKer) (x y : LatticeSite) : Summable fun z => f (z - x) * g (y - z) := by
  have h := (Equiv.subRight x).summable_iff.2 (summable_conv f g (y - x))
  refine h.congr fun z => ?_
  simp only [Function.comp_apply, Equiv.subRight_apply]; rw [show y - x - (z - x) = y - z by abel]

lemma tsum_mul_col (f g : BKer) (x y : LatticeSite) : ∑' z, f (x - z) * g (y - z) = (star f * g) (y - x) := by
  rw [← tsum_mul_row]
  exact tsum_congr fun z => by rw [star_apply, neg_sub]

lemma summable_mul_col (f g : BKer) (x y : LatticeSite) : Summable fun z => f (x - z) * g (y - z) := by
  refine (summable_mul_row (star f) g x y).congr fun z => ?_
  rw [star_apply, neg_sub]

lemma tsum_mul_out (f g : BKer) (x y : LatticeSite) : ∑' z, f (z - x) * g (z - y) = (f * star g) (y - x) := by
  rw [← tsum_mul_row]
  exact tsum_congr fun z => by rw [star_apply, neg_sub]

lemma tsum_up_mul {L : ℕ} (hL : L ≠ 0) (F g : BKer) (x y : LatticeSite) :
    ∑' w, F (w - y) * g (x - pos L w) = (up L F * g) (x - pos L y) := by
  rw [up_mul_apply hL, ← (Equiv.addRight y).tsum_eq]
  exact tsum_congr fun z => by
    simp only [Equiv.coe_addRight]
    rw [pos_add, show z + y - y = z by abel, show x - (pos L z + pos L y) = x - pos L y - pos L z by abel]

lemma summable_up_mul_col {L : ℕ} (hL : L ≠ 0) (F g : BKer) (x y : LatticeSite) :
    Summable fun z => g (pos L z - x) * F (y - z) := by
  have h1 : Summable fun z => g (pos L z - x) := by
    have h2 := (Equiv.subRight x).summable_iff.2 g.summable
    exact h2.comp_injective (@pos_injective L ⟨hL⟩)
  refine Summable.of_norm_bounded (h1.abs.mul_right (∑' z, |F z|)) fun z => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (F.summ.le_tsum _ fun _ _ => abs_nonneg _) (abs_nonneg _)

lemma tsum_mul_up {L : ℕ} (hL : L ≠ 0) (F g : BKer) (x y : LatticeSite) :
    ∑' z, g (pos L z - x) * F (y - z) = (g * up L F) (pos L y - x) := by
  rw [mul_comm, up_mul_apply hL, ← (Equiv.subLeft y).tsum_eq]
  refine tsum_congr fun z => ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  rw [pos_sub, mul_comm, show pos L y - pos L z - x = pos L y - x - pos L z by abel]

lemma tsum_fin_prod {n : ℕ} (G : Fin n × LatticeSite → ℝ) (h : ∀ i, Summable fun x => G (i, x)) :
    ∑' p, G p = ∑ i, ∑' x, G (i, x) := by
  have h1 : Summable G := by
    refine Summable.of_abs ((summable_prod_of_nonneg fun _ => abs_nonneg _).2 ⟨fun i => (h i).abs, ?_⟩)
    exact Summable.of_finite
  rw [h1.tsum_prod' h, tsum_fintype]

lemma tsum_fin_col {n : ℕ} (F G : Fin n → BKer) (x y : LatticeSite) :
    ∑' e : Fin n × LatticeSite, F e.1 (x - e.2) * G e.1 (y - e.2) = ∑ i, (star (F i) * G i) (y - x) :=
  (tsum_fin_prod (fun e : Fin n × LatticeSite => F e.1 (x - e.2) * G e.1 (y - e.2)) fun i => summable_mul_col (F i) (G i) x y).trans
    (Finset.sum_congr rfl fun i _ => tsum_mul_col (F i) (G i) x y)

lemma tsum_fin_row {n : ℕ} (F G : Fin n → BKer) (x y : LatticeSite) :
    ∑' e : Fin n × LatticeSite, F e.1 (e.2 - x) * G e.1 (y - e.2) = ∑ i, (F i * G i) (y - x) :=
  (tsum_fin_prod (fun e : Fin n × LatticeSite => F e.1 (e.2 - x) * G e.1 (y - e.2)) fun i => summable_mul_row (F i) (G i) x y).trans
    (Finset.sum_congr rfl fun i _ => tsum_mul_row (F i) (G i) x y)

lemma tsum_fin_up {n L : ℕ} (hL : L ≠ 0) (F G : Fin n → BKer) (x y : LatticeSite) :
    ∑' e : Fin n × LatticeSite, G e.1 (pos L e.2 - x) * F e.1 (y - e.2) = ∑ i, (G i * up L (F i)) (pos L y - x) :=
  (tsum_fin_prod (fun e : Fin n × LatticeSite => G e.1 (pos L e.2 - x) * F e.1 (y - e.2)) fun i =>
    summable_up_mul_col hL (F i) (G i) x y).trans (Finset.sum_congr rfl fun i _ => tsum_mul_up hL (F i) (G i) x y)

/-! ### Rows and columns -/

lemma sum_fin_prod_le {n : ℕ} {G : Fin n × LatticeSite → ℝ} (hG : ∀ p, 0 ≤ G p) {B : ℝ}
    (h : ∀ i (S : Finset LatticeSite), ∑ x ∈ S, G (i, x) ≤ B) (S : Finset (Fin n × LatticeSite)) : ∑ p ∈ S, G p ≤ n * B := by
  classical
  calc ∑ p ∈ S, G p ≤ ∑ p ∈ Finset.univ ×ˢ S.image Prod.snd, G p :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => by
          simp only [Finset.mem_product, Finset.mem_univ, true_and]; exact Finset.mem_image_of_mem _ hp) fun p _ _ => hG p
    _ = ∑ i, ∑ x ∈ S.image Prod.snd, G (i, x) := Finset.sum_product _ _ _
    _ ≤ ∑ _i : Fin n, B := Finset.sum_le_sum fun i _ => h i _
    _ = n * B := by simp

lemma Bd.row {a C : ℝ} {f : BKer} (h : Bd a C f) (u : LatticeSite) (S : Finset LatticeSite) :
    ∑ v ∈ S, |f (v - u)| * Real.exp (a * nrm (v - u)) ≤ C := by
  have h1 := h (S.map (Equiv.subRight u).toEmbedding)
  rw [Finset.sum_map] at h1; simpa using h1

lemma Bd.row' {a C : ℝ} {f : BKer} (h : Bd a C f) (u : LatticeSite) (S : Finset LatticeSite) :
    ∑ v ∈ S, |f (v - u)| * Real.exp (a * nrm (u - v)) ≤ C := by
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_)) (h.row u S)
  rw [← nrm_neg (u - v), neg_sub]

lemma Bd.col {a C : ℝ} {f : BKer} (h : Bd a C f) (u : LatticeSite) (S : Finset LatticeSite) :
    ∑ v ∈ S, |f (u - v)| * Real.exp (a * nrm (u - v)) ≤ C := by
  have h1 := h (S.map (Equiv.subLeft u).toEmbedding)
  rw [Finset.sum_map] at h1; simpa using h1

lemma Bd.col' {a C : ℝ} {f : BKer} (h : Bd a C f) (u : LatticeSite) (S : Finset LatticeSite) :
    ∑ v ∈ S, |f (u - v)| * Real.exp (a * nrm (v - u)) ≤ C := by
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_)) (h.col u S)
  rw [← nrm_neg (v - u), neg_sub]

/-- The constant of the row sums over the coarse lattice. -/
noncomputable def rowC (m : ℝ) : ℝ := Real.exp (m / 2) * (Real.exp m * expSum (m / 2))

lemma one_le_expSum {r : ℝ} (hr : 0 < r) : 1 ≤ expSum r := by
  unfold expSum; exact one_le_pow₀ (by linarith [show 0 < 2 / r by positivity])

lemma one_le_rowC {m : ℝ} (hm : 0 < m) : 1 ≤ rowC m := by
  have h1 : 1 ≤ Real.exp (m / 2) := Real.one_le_exp (by positivity)
  have h2 : 1 ≤ Real.exp m := Real.one_le_exp hm.le
  have h3 := one_le_expSum (half_pos hm)
  exact one_le_mul_of_one_le_of_one_le h1 (one_le_mul_of_one_le_of_one_le h2 h3)

variable {L : ℕ} {m B : ℝ} {f : BKer}

lemma siteDist_le (hL : L ≠ 0) (x y : LatticeSite) : siteDistToCoarse L x y ≤ nrm (pos L y - x) / L + 1 := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hL
  have hL0 : (0 : ℝ) < L := by linarith
  have key : ∀ u v : ℤ, |((u : ℝ) - blockCenterOffset L) / L - v| ≤ |((L * v - u : ℤ) : ℝ)| / L + 1 / 2 := fun u v => by
    have h1 : ((u : ℝ) - blockCenterOffset L) / L - v = -(((L * v - u : ℤ) : ℝ) / L) + -(blockCenterOffset L / L) := by
      push_cast; field_simp; ring
    have h2 : |blockCenterOffset L / L| ≤ 1 / 2 := by
      unfold blockCenterOffset
      rw [abs_of_nonneg (by have : 0 ≤ (L : ℝ) - 1 := by linarith
                            positivity), div_le_iff₀ hL0]; linarith
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_neg, abs_div, abs_of_pos hL0]; linarith
  have h1 := key x.1 y.1
  have h2 := key x.2 y.2
  simp only [siteDistToCoarse, nrm, pos, Prod.fst_sub, Prod.snd_sub]
  rw [add_div]; linarith

lemma exp_dist_le (hL : L ≠ 0) (hm : 0 < m) (hf : Pt (m / L) B f) (x y : LatticeSite) :
    |f (pos L y - x)| * Real.exp (m / 2 * siteDistToCoarse L x y) ≤ B * Real.exp (m / 2) * Real.exp (-(m / 2 / L * nrm (pos L y - x))) := by
  have hB := hf.nonneg
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have h1 : Real.exp (m / 2 * siteDistToCoarse L x y) ≤ Real.exp (m / 2 * (nrm (pos L y - x) / L + 1)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (siteDist_le hL x y) (by positivity))
  refine (mul_le_mul (hf _) h1 (Real.exp_pos _).le (by positivity)).trans (le_of_eq ?_)
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2; field_simp; ring

lemma coarse_sum (hL : L ≠ 0) (hm : 0 < m) (hf : Pt (m / L) B f) (x : LatticeSite) (S : Finset LatticeSite) :
    ∑ y ∈ S, |f (pos L y - x)| * Real.exp (m / 2 * siteDistToCoarse L x y) ≤ B * rowC m := by
  have hB := hf.nonneg
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  let y0 : LatticeSite := (x.1 / L, x.2 / L)
  have h0 : nrm (x - pos L y0) ≤ 2 * L := by
    have key : ∀ u : ℤ, |((u - L * (u / L) : ℤ) : ℝ)| ≤ L := fun u => by
      have hLz : (0 : ℤ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
      have h1 : u - L * (u / L) = u % L := by rw [Int.emod_def]
      rw [h1, abs_of_nonneg (by exact_mod_cast Int.emod_nonneg u hLz.ne')]
      exact_mod_cast (Int.emod_lt_of_pos u hLz).le
    have := key x.1
    have := key x.2
    simp only [nrm, pos, y0, Prod.fst_sub, Prod.snd_sub]; linarith
  have h1 : ∀ y, Real.exp (-(m / 2 / L * nrm (pos L y - x))) ≤ Real.exp m * Real.exp (-(m / 2 * nrm (y - y0))) := fun y => by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h2 : L * nrm (y - y0) ≤ nrm (pos L y - x) + 2 * L := by
      have h3 := nrm_add_le (pos L y - x) (x - pos L y0)
      rw [show pos L y - x + (x - pos L y0) = pos L (y - y0) by rw [pos_sub]; abel, nrm_pos] at h3
      linarith
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ m / 2 / L by positivity)
    have h5 : m / 2 / L * (L * nrm (y - y0)) = m / 2 * nrm (y - y0) := by field_simp
    have h6 : m / 2 / L * (nrm (pos L y - x) + 2 * L) = m / 2 / L * nrm (pos L y - x) + m := by field_simp
    linarith
  have h2 := sum_exp_le (half_pos hm) (S.map (Equiv.subRight y0).toEmbedding)
  rw [Finset.sum_map] at h2
  calc _ ≤ ∑ y ∈ S, B * Real.exp (m / 2) * (Real.exp m * Real.exp (-(m / 2 * nrm (y - y0)))) :=
        Finset.sum_le_sum fun y _ => (exp_dist_le hL hm hf x y).trans (mul_le_mul_of_nonneg_left (h1 y) (by positivity))
    _ = B * Real.exp (m / 2) * (Real.exp m * ∑ y ∈ S, Real.exp (-(m / 2 * nrm (y - y0)))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ B * Real.exp (m / 2) * (Real.exp m * expSum (m / 2)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) (by positivity)
        simpa using h2
    _ = _ := by unfold rowC; ring

lemma fine_sum (hL : L ≠ 0) (hm : 0 < m) (hf : Pt (m / L) B f) (y : LatticeSite) (S : Finset LatticeSite) :
    ∑ x ∈ S, |f (pos L y - x)| * Real.exp (m / 2 * siteDistToCoarse L x y) ≤ B * rowC m * (L : ℝ) ^ 2 := by
  have hB := hf.nonneg
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hL
  have hL0 : (0 : ℝ) < L := by linarith
  have h2 := sum_exp_le (show 0 < m / 2 / L by positivity) (S.map (Equiv.subLeft (pos L y)).toEmbedding)
  rw [Finset.sum_map] at h2
  have h4 : expSum (m / 2 / L) ≤ expSum (m / 2) * (L : ℝ) ^ 2 := by
    unfold expSum
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have : 2 / (m / 2 / L) = 2 / (m / 2) * L := by field_simp
    rw [this, add_mul]; linarith
  calc _ ≤ ∑ x ∈ S, B * Real.exp (m / 2) * Real.exp (-(m / 2 / L * nrm (pos L y - x))) :=
        Finset.sum_le_sum fun x _ => exp_dist_le hL hm hf x y
    _ = B * Real.exp (m / 2) * ∑ x ∈ S, Real.exp (-(m / 2 / L * nrm (pos L y - x))) := by rw [Finset.mul_sum]
    _ ≤ B * Real.exp (m / 2) * (expSum (m / 2) * (L : ℝ) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ h4) (by positivity)
        simpa using h2
    _ ≤ B * Real.exp (m / 2) * (Real.exp m * (expSum (m / 2) * (L : ℝ) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_left ?_ (Real.one_le_exp hm.le)) (by positivity)
        exact mul_nonneg (expSum_nonneg _) (by positivity)
    _ = _ := by unfold rowC; ring

/-! ### The operators of all depths at one block size -/

/-- `X = A d` as a column. -/
noncomputable def Xk (c0 : ℝ) (ell : Matrix (Fin 2) (Fin 2) BKer) : Matrix (Fin 4) (Fin 1) BKer := Am c0 ell * Dm

/-- **The operators of all depths at one block size, as elements of the kernel ring.** -/
structure RingFam (prof : SmoothL5Profile1D) (L : ℕ) (m C c0 : ℝ) (K π : ℕ → BKer) (ell : ℕ → Matrix (Fin 2) (Fin 2) BKer)
    (n : ℕ → Matrix (Fin 4) (Fin 4) BKer) (ν : ℕ → Matrix (Fin 5) (Fin 4) BKer) : Prop where
  hL : L ≠ 0
  hm : 0 < m
  hc0 : 0 < c0
  hc1 : c0 ≤ 1
  K_zero : K 0 = lap
  K_star : ∀ h, star (K h) = K h
  K_pi : ∀ h, K h * π h = star (bk prof L) * up L (K (h + 1))
  Q_pi : ∀ h, 1 - dn L (bk prof L * π h) = K (h + 1)
  XX : ∀ h, (Xk c0 (ell h))ᴴ * Xk c0 (ell h) = K h • (1 : Matrix (Fin 1) (Fin 1) BKer)
  e47 : ∀ h, ((n h)ᴴ * n h).map (dn L) + Xk c0 (ell (h + 1)) * (Xk c0 (ell (h + 1)))ᴴ + (ν h)ᴴ * ν h = 1
  e48 : ∀ h, (n h)ᴴ * Xk c0 (ell h) = bk prof L • (Xk c0 (ell (h + 1))).map (up L)
  e49 : ∀ h, n h * (Xk c0 (ell (h + 1))).map (up L) = π h • Xk c0 (ell h)
  e410 : ∀ h, ν h * Xk c0 (ell (h + 1)) = 0
  pi_one : ∀ h (x : LatticeSite), ∑' y, π h (pos L y - x) = 1
  pi_aff1 : ∀ h (x : LatticeSite), ∑' y : LatticeSite, π h (pos L y - x) * ((L : ℝ) * (y.1 : ℝ) + blockCenterOffset L) = x.1
  pi_aff2 : ∀ h (x : LatticeSite), ∑' y : LatticeSite, π h (pos L y - x) * ((L : ℝ) * (y.2 : ℝ) + blockCenterOffset L) = x.2
  ell_zero : ell 0 = cst (Real.sqrt (1 - c0)) • (1 : Matrix (Fin 2) (Fin 2) BKer)
  K_bd : HBd (1 / (L : ℝ)) m C K
  X_bd : ∀ e, HBd (1 / (L : ℝ)) m C fun h => Xk c0 (ell h) e 0
  ell_bd : ∀ i j, HBd (1 / (L : ℝ)) m C fun h => ell h i j
  ν_bd : ∀ i j, HBd (1 / (L : ℝ)) m C fun h => ν h i j
  pi_sm : HSm L 2 0 m C π
  n_sm : ∀ i j, HSm L 2 1 m C fun h => n h i j

lemma mem_steps {δ : LatticeSite} (hδ : δ ∈ ({(1, 0), (0, 1)} : Finset LatticeSite)) : ∃ k, δ = unitAxisStep k := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hδ
  rcases hδ with rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

lemma Sm.pt_one {s : ℕ} {C : ℝ} (h : Sm L 2 s m C f) (k : Fin 2) : Pt (m / L) (C * (1 / (L : ℝ)) ^ (s + 1)) (dd k * f) := by
  have h1 : Sm L 1 (s + 1) m C (dd k * f) := h.dd_mul k
  exact h1.pt

lemma Sm.pt_two {s : ℕ} {C : ℝ} (h : Sm L 2 s m C f) (k l : Fin 2) : Pt (m / L) (C * (1 / (L : ℝ)) ^ (s + 2)) (dd k * (dd l * f)) := by
  have h1 : Sm L 1 (s + 1) m C (dd l * f) := h.dd_mul l
  have h2 : Sm L 0 (s + 1 + 1) m C (dd k * (dd l * f)) := h1.dd_mul k
  exact h2.pt

lemma shift_one (f : BKer) (t x : LatticeSite) (k : Fin 2) :
    f (t - (x.1 + (unitAxisStep k).1, x.2 + (unitAxisStep k).2)) - f (t - x) = (dd k * f) (t - x) := by
  rw [dd_mul_apply]; congr 2
  ext <;> simp <;> ring

lemma shift_two (f : BKer) (t x : LatticeSite) (k l : Fin 2) :
    f (t - (x.1 + (unitAxisStep k).1 + (unitAxisStep l).1, x.2 + (unitAxisStep k).2 + (unitAxisStep l).2)) -
        f (t - (x.1 + (unitAxisStep k).1, x.2 + (unitAxisStep k).2)) -
      (f (t - (x.1 + (unitAxisStep l).1, x.2 + (unitAxisStep l).2)) - f (t - x)) = (dd k * (dd l * f)) (t - x) := by
  rw [dd_mul_apply, dd_mul_apply, dd_mul_apply]
  congr 2 <;> congr 1 <;> ext <;> simp <;> ring

end BKer

end PCMMassGap
