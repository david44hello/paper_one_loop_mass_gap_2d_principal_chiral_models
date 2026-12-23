-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.TransverseBoundModes
public import PCMMassGap.Proofs.TransverseBoundClose

/-!
# The concrete family of directions

The directions are `√w(k) ψ φ_k` for all frequencies `|k| ≤ K` and both real phases. This module
proves the properties `Fam` for them, and the cell bounds for the potentials `ψ φ / |k|` of the test
fields (TeX lines 309 to 317).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators

/-- The cutoff vanishes on the lines `x = 0`, `x = 1`, `y = 0`, `y = 1`. -/
lemma tbPsi_boundary (m : ℕ) {x y : ℝ} (h : x = 0 ∨ x = 1 ∨ y = 0 ∨ y = 1) : tbPsi m x y = 0 := by
  have h1 : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
  unfold tbPsi
  rcases h with h | h | h | h <;> simp [h, h1]

/-- Combination of finitely many cell functions with total absolute weight at most `4`. -/
lemma sum_sq_comb {α β : Type*} [Fintype α] (J : Finset β) (d : β → ℝ) (hd : ∑ j ∈ J, |d j| ≤ 4)
    (N : β → Fin 2 → α → ℝ) {K : ℝ} (hN : ∀ j ∈ J, ∀ μ, ∑ c, N j μ c ^ 2 ≤ K ^ 2) :
    ∑ c, (∑ j ∈ J, |d j| * ∑ μ, N j μ c) ^ 2 ≤ (8 * K) ^ 2 := by
  have h1 : ∀ c, (∑ j ∈ J, |d j| * ∑ μ, N j μ c) ^ 2 ≤
      4 * ∑ j ∈ J, |d j| * (2 * (N j 0 c ^ 2 + N j 1 c ^ 2)) := by
    intro c
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq J (fun j => Real.sqrt |d j|)
      (fun j => Real.sqrt |d j| * ∑ μ, N j μ c)
    have e1 : ∀ j, Real.sqrt |d j| * (Real.sqrt |d j| * ∑ μ, N j μ c) = |d j| * ∑ μ, N j μ c := by
      intro j; rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
    have e2 : ∀ j, Real.sqrt |d j| ^ 2 = |d j| := fun j => Real.sq_sqrt (abs_nonneg _)
    simp only [e1, e2, mul_pow] at h2
    refine h2.trans (mul_le_mul hd (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_
      (abs_nonneg _)) (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) (by norm_num))
    rw [Fin.sum_univ_two]
    nlinarith [sq_nonneg (N j 0 c - N j 1 c)]
  refine (Finset.sum_le_sum fun c _ => h1 c).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h3 : ∀ j ∈ J, ∑ c, |d j| * (2 * (N j 0 c ^ 2 + N j 1 c ^ 2)) ≤ |d j| * (4 * K ^ 2) := by
    intro j hj
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := hN j hj 0; have := hN j hj 1; linarith
  have h4 := Finset.sum_le_sum h3
  rw [← Finset.sum_mul] at h4
  have h5 := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ 4 * K ^ 2)
  nlinarith

namespace TBCell

variable {M : PCMGroupRep} (X : TBCell M)

/-- The parameters of the frequency separation: the lower cutoff `Mc`, the scale `H` of the weight,
the band `K` of the directions and the ratio `κ`. -/
structure Par (m : ℕ) (Mc H K κ : ℝ) : Prop where
  hM : 1 ≤ Mc
  hm : 9 * (m : ℝ) ≤ Mc
  hH : Mc ≤ H
  hHK : H ≤ K
  κ0 : 0 ≤ κ
  κ1 : κ ≤ 1
  hKL : K + Mc ≤ κ * X.L
  hlog : Real.log K ≤ X.h

lemma Par.K1 {X : TBCell M} {m : ℕ} {Mc H K κ : ℝ} (P : X.Par m Mc H K κ) : 1 ≤ K :=
  P.hM.trans (P.hH.trans P.hHK)

lemma Par.H0 {X : TBCell M} {m : ℕ} {Mc H K κ : ℝ} (P : X.Par m Mc H K κ) : 0 < H :=
  lt_of_lt_of_le one_pos (P.hM.trans P.hH)

/-- The index set of the directions: frequencies up to `K` and two phases. -/
abbrev Idx (K : ℝ) : Type := {n : ℤ × ℤ // n ∈ intFreqDisk2Pi K} × Bool

/-- The angle `r ψ φ` for a frequency, a phase and an amplitude. -/
noncomputable def ang (m : ℕ) (r : ℝ) (n : ℤ × ℤ) (σ : Bool) (x y : ℝ) : ℝ :=
  r * (tbPsi m x y * tbMode σ n x y)

/-- The size of a direction. -/
noncomputable def sz (Mc H : ℝ) (n : ℤ × ℤ) : ℝ := Real.sqrt (tbW Mc H n)

/-- The directions `√w(k) ψ φ_k`. -/
noncomputable def phi (m : ℕ) (Mc H K : ℝ) (i : Idx K) : ℝ → ℝ → ℝ := ang m (sz Mc H i.1.1) i.1.1 i.2

lemma vanish_ang (m : ℕ) (r : ℝ) (n : ℤ × ℤ) (σ : Bool) : X.Vanish (ang m r n σ) := by
  intro x hx
  have hS := X.S_ne
  have hb : ((x.1 : ℝ) / (X.S : ℝ) = 0 ∨ (x.1 : ℝ) / (X.S : ℝ) = 1 ∨ (x.2 : ℝ) / (X.S : ℝ) = 0 ∨
      (x.2 : ℝ) / (X.S : ℝ) = 1) := by
    have h := (Finset.mem_filter.mp hx).2
    have hc : (((X.R * X.L : ℕ) : ℤ) : ℝ) = (X.S : ℝ) := by unfold S; push_cast; rfl
    rcases h with h | h | h | h
    · left; rw [h]; simp
    · right; left; rw [h, hc]; exact div_self hS
    · right; right; left; rw [h]; simp
    · right; right; right; rw [h, hc]; exact div_self hS
  unfold ang
  rw [tbPsi_boundary m hb]; ring

lemma ang_expand (m : ℕ) (r : ℝ) (n : ℤ × ℤ) (σ : Bool) (x y : ℝ) :
    ang m r n σ x y = ∑ j ∈ tbIdx m, (r * tbCoef m j) * tbMode σ (n + tbShift m j) x y := by
  unfold ang
  rw [tbPsi_mul_tbMode, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma sum_abs_scaled (m : ℕ) {r : ℝ} (hr : 0 ≤ r) : ∑ j ∈ tbIdx m, |r * tbCoef m j| ≤ 4 * r := by
  simp_rw [abs_mul, abs_of_nonneg hr]
  rw [← Finset.mul_sum]
  nlinarith [sum_abs_tbCoef_le m]

/-- Cell bounds for one angle `r ψ φ`. -/
lemma ang_cell {m : ℕ} {Mc H K κ : ℝ} (P : X.Par m Mc H K κ) {r : ℝ} (hr : 0 ≤ r) {n : ℤ × ℤ}
    (hn : norm2Pi n + Mc ≤ κ * X.L) (σ : Bool) :
    X.CellBd (fun _ => ang m r n σ) (fun _ => 4 * r) (fun _ => κ * (8 * r)) := by
  have hκ0 := P.κ0
  have h1 := CellBd.sum (X := X) (tbIdx m) (fun j => r * tbCoef m j)
    (f := fun j _ => tbMode σ (n + tbShift m j)) (N := fun _ _ => 1) (O := fun _ _ => 2 * κ)
    fun j hj => X.mode_cell σ ((norm2Pi_add_le' _ _).trans (by
      have := norm2Pi_tbShift_le m hj; have := P.hm; linarith))
  have h2 : (fun (_ : Fin 2) x y => ∑ j ∈ tbIdx m, (r * tbCoef m j) * tbMode σ (n + tbShift m j) x y) =
      fun _ => ang m r n σ := by funext _ x y; exact (ang_expand m r n σ x y).symm
  rw [h2] at h1
  have h3 := sum_abs_scaled m hr
  refine h1.mono (fun c => ?_) (fun c => ?_)
  · simpa using h3
  · rw [← Finset.sum_mul]
    calc _ ≤ 4 * r * (2 * κ) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = _ := by ring

/-- Cell bounds for the gradient of one angle `r ψ φ`. -/
lemma cd_ang_cell {m : ℕ} {Mc H K κ : ℝ} (P : X.Par m Mc H K κ) {r ρ : ℝ} (hr : 0 ≤ r) {n : ℤ × ℤ}
    (hn : norm2Pi n + Mc ≤ κ * X.L) (hρ : r * (norm2Pi n + Mc) ≤ ρ) (σ : Bool) :
    X.CellBd (tbCd X.S (ang m r n σ)) (fun _ => 8 * ρ) (fun _ => κ * (16 * ρ)) := by
  have hκ0 := P.κ0
  have hM := P.hM
  have hn0 := norm2Pi_nonneg n
  have hnj : ∀ j ∈ tbIdx m, norm2Pi (n + tbShift m j) ≤ norm2Pi n + Mc := fun j hj =>
    (norm2Pi_add_le' _ _).trans (by have := norm2Pi_tbShift_le m hj; have := P.hm; linarith)
  let e : ((ℕ × ℕ) × (Bool × Bool)) → Fin 2 → ℝ := fun j μ =>
    2 * X.S * Real.sin (Real.pi * tbK (n + tbShift m j) μ / X.S) * tbSgn σ
  have he : ∀ j ∈ tbIdx m, ∀ μ, |e j μ| ≤ norm2Pi n + Mc := fun j hj μ => by
    dsimp only [e]
    rw [abs_mul, abs_tbSgn, mul_one]
    exact (abs_cd_mult_le X.S_real_pos _ μ).trans (hnj j hj)
  have hone : ∀ j ∈ tbIdx m, ∀ μ, X.CellBd (fun _ x y => e j μ * tbMode (!σ) (n + tbShift m j) x y)
      (fun _ => norm2Pi n + Mc) (fun _ => (norm2Pi n + Mc) * (2 * κ)) := by
    intro j hj μ
    have h1 := CellBd.sum (X := X) ({()} : Finset Unit) (fun _ => e j μ)
      (f := fun _ _ => tbMode (!σ) (n + tbShift m j)) (N := fun _ _ => 1) (O := fun _ _ => 2 * κ)
      fun _ _ => X.mode_cell (!σ) ((hnj j hj).trans hn)
    simp only [Finset.sum_singleton] at h1
    exact h1.mono (fun c => by simpa using he j hj μ)
      (fun c => mul_le_mul_of_nonneg_right (he j hj μ) (by positivity))
  have hpair : ∀ j ∈ tbIdx m, X.CellBd (fun μ x y => e j μ * tbMode (!σ) (n + tbShift m j) x y)
      (fun _ => 2 * (norm2Pi n + Mc)) (fun _ => 2 * ((norm2Pi n + Mc) * (2 * κ))) := by
    intro j hj
    have h1 := CellBd.pair (X := X) (f := fun μ x y => e j μ * tbMode (!σ) (n + tbShift m j) x y)
      (fun μ => hone j hj μ)
    exact h1.mono (fun c => by rw [Fin.sum_univ_two]; linarith) (fun c => by rw [Fin.sum_univ_two]; linarith)
  have hsum := CellBd.sum (X := X) (tbIdx m) (fun j => r * tbCoef m j) hpair
  have hfun : (fun μ x y => ∑ j ∈ tbIdx m, (r * tbCoef m j) *
      (e j μ * tbMode (!σ) (n + tbShift m j) x y)) = tbCd X.S (ang m r n σ) := by
    funext μ x y
    have h2 : ang m r n σ = fun x y =>
        ∑ j ∈ tbIdx m, (r * tbCoef m j) * tbMode σ (n + tbShift m j) x y := by
      funext x y; exact ang_expand m r n σ x y
    rw [h2, tbCd_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [tbCd_mode X.S_ne]
  rw [hfun] at hsum
  have h3 := sum_abs_scaled m hr
  have hT : 0 ≤ norm2Pi n + Mc := by linarith
  refine hsum.mono (fun c => ?_) (fun c => ?_)
  · rw [← Finset.sum_mul]
    calc _ ≤ 4 * r * (2 * (norm2Pi n + Mc)) := mul_le_mul_of_nonneg_right h3 (by linarith)
      _ ≤ _ := by nlinarith
  · rw [← Finset.sum_mul]
    calc _ ≤ 4 * r * (2 * ((norm2Pi n + Mc) * (2 * κ))) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = κ * (16 * (r * (norm2Pi n + Mc))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hκ0

lemma sz_nonneg (Mc H : ℝ) (n : ℤ × ℤ) : 0 ≤ sz Mc H n := Real.sqrt_nonneg _

lemma sz_sq {Mc H : ℝ} (hM : 1 ≤ Mc) (n : ℤ × ℤ) : sz Mc H n ^ 2 = tbW Mc H n :=
  Real.sq_sqrt (tbW_pos hM n).le

lemma sz_mul_le {Mc H : ℝ} (hM : 1 ≤ Mc) (hH : 0 < H) (n : ℤ × ℤ) :
    sz Mc H n * (norm2Pi n + Mc) ≤ 1 := by
  have h1 := tbW_mul_sq_le_one hM hH n
  have h0 := norm2Pi_nonneg n
  have h2 : (sz Mc H n * (norm2Pi n + Mc)) ^ 2 ≤ 1 ^ 2 := by
    rw [mul_pow, sz_sq hM, one_pow, add_comm (norm2Pi n), mul_comm]; exact h1
  exact (abs_le_of_sq_le_sq' h2 zero_le_one).2

lemma sz_le_inv {Mc H : ℝ} (hM : 1 ≤ Mc) (hH : 0 < H) (n : ℤ × ℤ) :
    sz Mc H n ≤ (Mc + norm2Pi n)⁻¹ := by
  have h1 := sz_mul_le hM hH n
  have h0 := norm2Pi_nonneg n
  rw [le_inv_comm₀ (by
    have := tbW_pos (H := H) hM n
    unfold sz; positivity) (by linarith)]
  rw [le_inv_comm₀ (by linarith) (by
    have := tbW_pos (H := H) hM n
    unfold sz; positivity)]
  rw [← one_div, le_div_iff₀ (by linarith), add_comm Mc]; exact h1

/-- The Fourier coefficients of a combination of the directions. -/
noncomputable def cf (Mc H K : ℝ) (y : Idx K → ℝ) (n : ℤ × ℤ) (τ : Bool) : ℝ :=
  if h : n ∈ intFreqDisk2Pi K then y (⟨n, h⟩, τ) * sz Mc H n else 0

lemma sum_idx (K : ℝ) (g : ℤ × ℤ → Bool → ℝ) :
    ∑ i : Idx K, g i.1.1 i.2 = ∑ n ∈ intFreqDisk2Pi K, ∑ τ : Bool, g n τ := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_coe_sort (intFreqDisk2Pi K) (fun n => ∑ τ : Bool, g n τ)

lemma phi_comb (m : ℕ) (Mc H K : ℝ) (y : Idx K → ℝ) (x z : ℝ) :
    ∑ i, y i * phi m Mc H K i x z =
      ∑ j ∈ tbIdx m, tbCoef m j * tbSum (intFreqDisk2Pi K) (tbShift m j) (cf Mc H K y) x z := by
  have h1 : ∀ i : Idx K, y i * phi m Mc H K i x z =
      ∑ j ∈ tbIdx m, tbCoef m j * (cf Mc H K y i.1.1 i.2 * tbMode i.2 (i.1.1 + tbShift m j) x z) := by
    intro i
    unfold phi cf
    rw [ang_expand, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dif_pos i.1.2]; ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  exact sum_idx K fun n τ => cf Mc H K y n τ * tbMode τ (n + tbShift m j) x z

/-- Square sums of the coefficients after a multiplier, with or without exchange of the phases. -/
lemma cf_sq_le {Mc H K : ℝ} (hM : 1 ≤ Mc) (y : Idx K → ℝ) (e : ℤ × ℤ → Bool → ℝ) {q : ℝ}
    (he : ∀ n ∈ intFreqDisk2Pi K, ∀ τ, e n τ ^ 2 * tbW Mc H n ≤ q ^ 2) :
    (∑ n ∈ intFreqDisk2Pi K, ∑ τ : Bool, (e n τ * cf Mc H K y n τ) ^ 2 ≤ q ^ 2 * ∑ i, y i ^ 2) ∧
    ∑ n ∈ intFreqDisk2Pi K, ∑ τ : Bool, (e n τ * cf Mc H K y n (!τ)) ^ 2 ≤ q ^ 2 * ∑ i, y i ^ 2 := by
  have h1 : ∀ n (hn : n ∈ intFreqDisk2Pi K) τ τ', (e n τ * cf Mc H K y n τ') ^ 2 ≤
      q ^ 2 * y (⟨n, hn⟩, τ') ^ 2 := by
    intro n hn τ τ'
    unfold cf
    rw [dif_pos hn]
    calc _ = (e n τ ^ 2 * sz Mc H n ^ 2) * y (⟨n, hn⟩, τ') ^ 2 := by ring
      _ ≤ _ := by rw [sz_sq hM]; exact mul_le_mul_of_nonneg_right (he n hn τ) (sq_nonneg _)
  have h2 : ∑ i, y i ^ 2 = ∑ n : {n : ℤ × ℤ // n ∈ intFreqDisk2Pi K}, ∑ τ : Bool, y (n, τ) ^ 2 :=
    Fintype.sum_prod_type _
  rw [h2, Finset.mul_sum]
  constructor
  · rw [← Finset.sum_coe_sort (intFreqDisk2Pi K)]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun τ _ => h1 n.1 n.2 τ τ
  · rw [← Finset.sum_coe_sort (intFreqDisk2Pi K)]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [Fintype.sum_bool, Fintype.sum_bool]
    have a1 := h1 n.1 n.2 true false
    have a2 := h1 n.1 n.2 false true
    simp only [Bool.not_true, Bool.not_false]
    linarith

/-- Synthesis for a multiplier family: the common step of the gradient and the average bounds. -/
lemma synth_aux {m : ℕ} {Mc H K κ : ℝ} (P : X.Par m Mc H K κ)
    (b : ((ℕ × ℕ) × (Bool × Bool)) → Fin 2 → ℤ × ℤ → Bool → ℝ) {q Z : ℝ} (hq : 0 ≤ q) (hZ : 0 ≤ Z)
    (hb : ∀ j ∈ tbIdx m, ∀ μ, ∑ n ∈ intFreqDisk2Pi K, ∑ τ : Bool, b j μ n τ ^ 2 ≤ (q * Z) ^ 2) :
    ∃ N O : Fin X.L × Fin X.L → ℝ,
      X.CellBd (fun μ x z => ∑ j ∈ tbIdx m, tbCoef m j *
        tbSum (intFreqDisk2Pi K) (tbShift m j) (b j μ) x z) N O ∧
      ∑ c, N c ^ 2 ≤ (200 * X.L * (q * Z)) ^ 2 ∧ ∑ c, O c ^ 2 ≤ (κ * 200 * X.L * (q * Z)) ^ 2 := by
  classical
  have hκ0 := P.κ0
  have hL := X.L_pos
  have hK0 : 0 ≤ K := zero_le_one.trans P.K1
  have hD : ∀ j ∈ tbIdx m, ∀ n ∈ intFreqDisk2Pi K, norm2Pi (n + tbShift m j) ≤ κ * X.L := by
    intro j hj n hn
    have h1 := norm2Pi_tbShift_le m hj
    have h2 := (mem_disk_iff hK0).mp hn
    have h3 := P.hm; have h4 := P.hKL
    exact (norm2Pi_add_le' _ _).trans (by linarith)
  have hex : ∀ j μ, ∃ N O : Fin X.L × Fin X.L → ℝ, j ∈ tbIdx m →
      (X.CellBd (fun _ => tbSum (intFreqDisk2Pi K) (tbShift m j) (b j μ)) N O ∧
        ∑ c, N c ^ 2 ≤ (8 * X.L * (q * Z)) ^ 2 ∧ ∑ c, O c ^ 2 ≤ (24 * κ * X.L * (q * Z)) ^ 2) := by
    intro j μ
    by_cases hj : j ∈ tbIdx m
    · obtain ⟨N, O, h1, h2, h3⟩ := X.tbSum_cell (intFreqDisk2Pi K) (tbShift m j) hκ0 P.κ1 (hD j hj) (b j μ)
      refine ⟨N, O, fun _ => ⟨h1, h2.trans ?_, h3.trans ?_⟩⟩
      · refine (mul_le_mul_of_nonneg_left (hb j hj μ) (by positivity)).trans (le_of_eq (by ring))
      · refine (mul_le_mul_of_nonneg_left (hb j hj μ) (by positivity)).trans (le_of_eq (by ring))
    · exact ⟨fun _ => 0, fun _ => 0, fun h => absurd h hj⟩
  choose N O hNO using hex
  refine ⟨fun c => ∑ j ∈ tbIdx m, |tbCoef m j| * ∑ μ, N j μ c,
    fun c => ∑ j ∈ tbIdx m, |tbCoef m j| * ∑ μ, O j μ c, ?_, ?_, ?_⟩
  · exact CellBd.sum (X := X) (tbIdx m) (tbCoef m)
      (f := fun j μ => tbSum (intFreqDisk2Pi K) (tbShift m j) (b j μ))
      (N := fun j c => ∑ μ, N j μ c) (O := fun j c => ∑ μ, O j μ c)
      fun j hj => CellBd.pair fun μ => (hNO j μ hj).1
  · have h := sum_sq_comb (tbIdx m) (tbCoef m) (sum_abs_tbCoef_le m) N
      (K := 8 * X.L * (q * Z)) fun j hj μ => (hNO j μ hj).2.1
    refine h.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    have : 0 ≤ X.L * (q * Z) := by positivity
    nlinarith
  · have h := sum_sq_comb (tbIdx m) (tbCoef m) (sum_abs_tbCoef_le m) O
      (K := 24 * κ * X.L * (q * Z)) fun j hj μ => (hNO j μ hj).2.2
    refine h.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    have : 0 ≤ κ * X.L * (q * Z) := by positivity
    nlinarith

lemma L_le_S : (X.L : ℝ) ≤ X.S := by
  rw [X.S_cast]; exact le_mul_of_one_le_left X.L_pos.le (by exact_mod_cast X.hR)

/-- The directions `√w(k) ψ φ_k`, `|k| ≤ K`, have all the properties collected in `Fam`. -/
theorem fam_phi {m : ℕ} {Mc H K κ : ℝ} (P : X.Par m Mc H K κ) :
    X.Fam (phi m Mc H K) (fun i => sz Mc H i.1.1) κ 200 := by
  have hκ0 := P.κ0
  have hL := X.L_pos
  have hS := X.S_real_pos
  have hM := P.hM
  have hH := P.H0
  have hK1 := P.K1
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have hband : ∀ i : Idx K, norm2Pi i.1.1 + Mc ≤ κ * X.L := fun i => by
    have h2 := (mem_disk_iff hK0).mp i.1.2; have := P.hKL; linarith
  have hsplit : ∀ y : Idx K → ℝ, (fun x z => ∑ i, y i * phi m Mc H K i x z) =
      fun x z => ∑ j ∈ tbIdx m, tbCoef m j *
        tbSum (intFreqDisk2Pi K) (tbShift m j) (cf Mc H K y) x z := by
    intro y; funext x z; exact phi_comb m Mc H K y x z
  have hnj : ∀ j ∈ tbIdx m, ∀ n, norm2Pi (n + tbShift m j) ≤ Mc + norm2Pi n := fun j hj n =>
    (norm2Pi_add_le' _ _).trans (by have := norm2Pi_tbShift_le m hj; have := P.hm; linarith)
  refine ⟨hκ0, P.κ1, by norm_num, fun i => X.vanish_ang m _ _ _, fun i => sz_nonneg _ _ _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- gradient synthesis
    intro y
    have hZ := en_nonneg y
    let b : ((ℕ × ℕ) × (Bool × Bool)) → Fin 2 → ℤ × ℤ → Bool → ℝ := fun j μ n σ =>
      2 * X.S * Real.sin (Real.pi * tbK (n + tbShift m j) μ / X.S) * tbSgn (!σ) * cf Mc H K y n (!σ)
    have hb : ∀ j ∈ tbIdx m, ∀ μ, ∑ n ∈ intFreqDisk2Pi K, ∑ τ : Bool, b j μ n τ ^ 2 ≤ (1 * en y) ^ 2 := by
      intro j hj μ
      have h1 := (cf_sq_le (H := H) hM y (fun n σ =>
        2 * X.S * Real.sin (Real.pi * tbK (n + tbShift m j) μ / X.S) * tbSgn (!σ)) (q := 1)
        fun n _ τ => by
          have a1 := abs_cd_mult_le hS (n + tbShift m j) μ
          have a2 := a1.trans (hnj j hj n)
          have a3 := sq_le_sq.mpr (a2.trans (le_abs_self _))
          have a4 := tbW_mul_sq_le_one hM hH n
          have a5 := (tbW_pos (H := H) hM n).le
          rw [mul_pow, tbSgn_sq, mul_one, one_pow]
          exact (mul_le_mul_of_nonneg_right a3 a5).trans a4).2
      rw [one_mul, en_sq]; rwa [one_pow, one_mul] at h1
    obtain ⟨N, O, h1, h2, h3⟩ := X.synth_aux P b zero_le_one hZ hb
    refine ⟨N, O, ?_, h2.trans (le_of_eq (by ring)), h3.trans (le_of_eq (by ring))⟩
    have hf : tbCd X.S (fun x z => ∑ i, y i * phi m Mc H K i x z) = fun μ x z =>
        ∑ j ∈ tbIdx m, tbCoef m j * tbSum (intFreqDisk2Pi K) (tbShift m j) (b j μ) x z := by
      funext μ x z
      rw [hsplit y, tbCd_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [tbCd_tbSum X.S_ne]
    rw [hf]; exact h1
  · -- endpoint averages
    intro y
    have hZ := en_nonneg y
    have hLS := X.L_le_S
    let b : ((ℕ × ℕ) × (Bool × Bool)) → Fin 2 → ℤ × ℤ → Bool → ℝ := fun j μ n σ =>
      (Real.cos (Real.pi * tbK (n + tbShift m j) μ / X.S) - 1) * cf Mc H K y n σ
    have hq0 : 0 ≤ κ / X.L := by positivity
    have hb : ∀ j ∈ tbIdx m, ∀ μ, ∑ n ∈ intFreqDisk2Pi K, ∑ τ : Bool, b j μ n τ ^ 2 ≤
        (κ / X.L * en y) ^ 2 := by
      intro j hj μ
      have h1 := (cf_sq_le (H := H) hM y (fun n _ =>
        Real.cos (Real.pi * tbK (n + tbShift m j) μ / X.S) - 1) (q := κ / X.L)
        fun n hn τ => by
          have a1 := abs_av_mult_le hS (n + tbShift m j) μ
          have a2 := hnj j hj n
          have a0 := norm2Pi_nonneg (n + tbShift m j)
          have a0' := norm2Pi_nonneg n
          have a3 := sq_le_sq.mpr (a1.trans (le_abs_self _))
          have a4 := tbW_mul_sq_le_one hM hH n
          have a5 := (tbW_pos (H := H) hM n).le
          have a6 : Mc + norm2Pi n ≤ κ * X.L := by
            have := hband (⟨n, hn⟩, true); linarith
          have a7 : (norm2Pi (n + tbShift m j) ^ 2 / (X.S : ℝ) ^ 2) ^ 2 ≤
              (Mc + norm2Pi n) ^ 2 * (κ / X.L) ^ 2 := by
            have b1 : norm2Pi (n + tbShift m j) ^ 2 / (X.S : ℝ) ^ 2 ≤ (Mc + norm2Pi n) * (κ / X.L) := by
              rw [div_le_iff₀ (by positivity)]
              have c1 : norm2Pi (n + tbShift m j) ^ 2 ≤ (Mc + norm2Pi n) * (κ * X.L) := by
                rw [sq]; exact mul_le_mul a2 (a2.trans a6) a0 (by linarith)
              have c2 : (X.L : ℝ) ^ 2 ≤ (X.S : ℝ) ^ 2 := pow_le_pow_left₀ hL.le hLS 2
              have c3 : κ * X.L ≤ κ / X.L * (X.S : ℝ) ^ 2 := by
                rw [div_mul_eq_mul_div, le_div_iff₀ hL]
                calc κ * X.L * X.L = κ * (X.L : ℝ) ^ 2 := by ring
                  _ ≤ _ := mul_le_mul_of_nonneg_left c2 hκ0
              refine c1.trans ?_
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left c3 (by linarith)
            rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) b1 2
          calc _ ≤ ((Mc + norm2Pi n) ^ 2 * (κ / X.L) ^ 2) * tbW Mc H n :=
                mul_le_mul_of_nonneg_right (a3.trans a7) a5
            _ = ((Mc + norm2Pi n) ^ 2 * tbW Mc H n) * (κ / X.L) ^ 2 := by ring
            _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) a4).1
      rw [mul_pow, en_sq]; exact h1
    obtain ⟨N, O, h1, h2, h3⟩ := X.synth_aux P b hq0 hZ hb
    refine ⟨N, O, ?_, h2.trans (le_of_eq (by field_simp)), h3.trans ?_⟩
    · have hf : (fun μ x z => tbAv X.S (fun x z => ∑ i, y i * phi m Mc H K i x z) μ x z -
          ∑ i, y i * phi m Mc H K i x z) = fun μ x z =>
          ∑ j ∈ tbIdx m, tbCoef m j * tbSum (intFreqDisk2Pi K) (tbShift m j) (b j μ) x z := by
        funext μ x z
        have e1 : ∑ i, y i * phi m Mc H K i x z = ∑ j ∈ tbIdx m, tbCoef m j *
            tbSum (intFreqDisk2Pi K) (tbShift m j) (cf Mc H K y) x z := phi_comb m Mc H K y x z
        rw [hsplit y, tbAv_sum, e1, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_sub, tbAv_tbSum X.S_ne]
      rw [hf]; exact h1
    · refine pow_le_pow_left₀ (by positivity) ?_ 2
      have e1 : κ * 200 * X.L * (κ / X.L * en y) = κ * (κ * 200 * en y) := by field_simp
      rw [e1]
      exact mul_le_of_le_one_left (by positivity) P.κ1
  · intro i
    have h := X.cd_ang_cell P (sz_nonneg Mc H i.1.1) (hband i) (sz_mul_le hM hH i.1.1) i.2
    exact h.mono (fun _ => by norm_num) (fun _ => by have := P.κ1; linarith)
  · intro i
    have hs := sz_nonneg Mc H i.1.1
    have h := X.ang_cell P hs (hband i) i.2
    exact h.mono (fun _ => by linarith) (fun _ => mul_le_mul_of_nonneg_left (by linarith) hκ0)
  · have h1 : Fintype.card (Idx K) = (intFreqDisk2Pi K).card * 2 := by
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool]
    rw [h1]; push_cast
    have h2 := card_disk_le hK1
    have h3 : K ≤ κ * X.L := by have := P.hKL; linarith
    have h4 := pow_le_pow_left₀ hK0 h3 2
    nlinarith
  · have h1 := sum_idx K fun n _ => sz Mc H n
    rw [h1]
    have h2 : ∑ n ∈ intFreqDisk2Pi K, ∑ _τ : Bool, sz Mc H n ≤
        2 * ∑ n ∈ intFreqDisk2Pi K, (Mc + norm2Pi n)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      rw [Fintype.sum_bool]
      have := sz_le_inv hM hH n; linarith
    have h3 := sum_inv_disk_le hM hK1
    have h4 : K ≤ κ * X.L := by have := P.hKL; linarith
    linarith
  · have h1 := sum_idx K fun n _ => sz Mc H n ^ 2
    rw [h1]
    have h2 : ∑ n ∈ intFreqDisk2Pi K, ∑ _τ : Bool, sz Mc H n ^ 2 ≤
        2 * ∑ n ∈ intFreqDisk2Pi K, (Mc + norm2Pi n)⁻¹ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      rw [Fintype.sum_bool, sz_sq hM]
      have := tbW_le_inv_sq hM hH n; linarith
    have h3 := sum_inv_sq_disk_le hM hK1
    have h4 := P.hlog; have h5 := X.hh
    linarith

end TBCell

end PCMMassGap
