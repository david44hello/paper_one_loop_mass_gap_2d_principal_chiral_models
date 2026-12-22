-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvGaussBase30B
public import PCMMassGap.Proofs.SectionThreeGasSectorMoeb30B
import Mathlib

/-!
# Section 3, the gas of one step: the pieces of a resolvent that visit exactly one set

`v1.tex` lines 1099-1110. For `X_I = (1 + E_I)⁻¹ - 1` with the restriction `E_I` of a small matrix, `moeb` keeps
the paths that visit exactly the sites of `J`. Each site costs a factor `w`, and `J` is joined by steps of `E`.

The proof does not expand in paths. For set functions `F` with matrix values put
`‖F‖ = sup_x ∑_y ∑_S |moeb F S x y| W(S, x, y)`. If `W(S ∪ S', x, y) ≤ W(S, x, z) W(S', z, y)`, this norm is
submultiplicative, and `X = -E - E X` gives `‖X‖ ≤ 2 ‖E‖`. The weight is `w ^ |S|` on joined sets that contain
both sites, and an arbitrarily large number on all others.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

/-! ### 1. Products of set functions -/

lemma envq_moeb_mul {A : Type*} [Fintype A] (f g : Finset A → ℝ) (J : Finset A) :
    moeb (fun I => f I * g I) J =
      ∑ p : Finset A × Finset A, moeb f p.1 * moeb g p.2 * if p.1 ∪ p.2 = J then 1 else 0 := by
  have h : (fun I => f I * g I) = fun I => ∑ p : Finset A × Finset A,
      moeb f p.1 * moeb g p.2 * if p.1 ∪ p.2 ⊆ I then 1 else 0 := by
    funext I
    conv_lhs => rw [secw_moeb_repr f I, secw_moeb_repr g I, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h1 : p.1 ⊆ I <;> by_cases h2 : p.2 ⊆ I <;> simp [Finset.union_subset_iff, h1, h2]
  rw [h, secw_moeb_sum_smul Finset.univ (fun p : Finset A × Finset A => moeb f p.1 * moeb g p.2)
    (fun p I => if p.1 ∪ p.2 ⊆ I then 1 else 0)]
  exact Finset.sum_congr rfl fun p _ => by rw [secw_moeb_ind]

lemma envq_moeb_sum {A κ : Type*} (s : Finset κ) (F : κ → Finset A → ℝ) (J : Finset A) :
    moeb (fun I => ∑ k ∈ s, F k I) J = ∑ k ∈ s, moeb (F k) J := by
  have h := secw_moeb_sum_smul s (fun _ => 1) F J
  simpa only [one_mul] using h

lemma envq_moeb_cut {A : Type*} [Fintype A] (B : Matrix A A ℝ) (x y : A) (S : Finset A) :
    moeb (fun I => cutMat I B x y) S = if ({x, y} : Finset A) = S then B x y else 0 := by
  have h : (fun I => cutMat I B x y) =
      fun I => ∑ k ∈ ({()} : Finset Unit), B x y * if ({x, y} : Finset A) ⊆ I then 1 else 0 := by
    funext I
    simp [cutMat, Finset.insert_subset_iff]
  rw [h, secw_moeb_sum_smul ({()} : Finset Unit) (fun _ => B x y) fun _ I => if ({x, y} : Finset A) ⊆ I then 1 else 0]
  simp [secw_moeb_ind]

/-! ### 2. Weighted rows -/

/-- Weighted row sum of a set function with matrix values. -/
noncomputable def envqRow {A : Type*} [Fintype A] (W : Finset A → A → A → ℝ) (F : Finset A → Matrix A A ℝ) (x : A) :
    ℝ := ∑ y, ∑ S, |moeb (fun I => F I x y) S| * W S x y

section Row

variable {A : Type*} [Fintype A] {W : Finset A → A → A → ℝ} (hW0 : ∀ S x y, 0 ≤ W S x y)
  (hW : ∀ S S' x y z, W (S ∪ S') x y ≤ W S x z * W S' z y)

include hW0

lemma envq_wrow_nonneg (F : Finset A → Matrix A A ℝ) (x : A) : 0 ≤ envqRow W F x :=
  Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun S _ => mul_nonneg (abs_nonneg _) (hW0 S x y)

include hW in
lemma envq_wrow_mul_le (F G : Finset A → Matrix A A ℝ) (x : A) :
    envqRow W (fun I => F I * G I) x ≤ ∑ z, (∑ S, |moeb (fun I => F I x z) S| * W S x z) * envqRow W G z := by
  have h1 : ∀ y J, |moeb (fun I => (F I * G I) x y) J| * W J x y ≤
      ∑ z, ∑ p : Finset A × Finset A, |moeb (fun I => F I x z) p.1| * |moeb (fun I => G I z y) p.2| *
        ((if p.1 ∪ p.2 = J then 1 else 0) * W J x y) := fun y J => by
    have e1 : moeb (fun I => (F I * G I) x y) J = ∑ z, moeb (fun I => F I x z * G I z y) J := by
      simp only [Matrix.mul_apply]
      exact envq_moeb_sum Finset.univ (fun z I => F I x z * G I z y) J
    rw [e1]
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (hW0 J x y)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [envq_moeb_mul]
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (hW0 J x y)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ => le_of_eq ?_
    rw [abs_mul, abs_mul, mul_assoc]
    congr 2
    split_ifs <;> simp
  calc envqRow W (fun I => F I * G I) x
      ≤ ∑ y, ∑ J, ∑ z, ∑ p : Finset A × Finset A, |moeb (fun I => F I x z) p.1| *
          |moeb (fun I => G I z y) p.2| * ((if p.1 ∪ p.2 = J then 1 else 0) * W J x y) :=
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun J _ => h1 y J
    _ = ∑ y, ∑ z, ∑ p : Finset A × Finset A, |moeb (fun I => F I x z) p.1| * |moeb (fun I => G I z y) p.2| *
          W (p.1 ∪ p.2) x y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        simp
    _ ≤ ∑ y, ∑ z, ∑ p : Finset A × Finset A, (|moeb (fun I => F I x z) p.1| * W p.1 x z) *
          (|moeb (fun I => G I z y) p.2| * W p.2 z y) := by
        refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun p _ => ?_
        refine (mul_le_mul_of_nonneg_left (hW p.1 p.2 x y z) (by positivity)).trans (le_of_eq ?_)
        ring
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        unfold envqRow
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        rfl

include hW in
lemma envq_wrow_mul {F G : Finset A → Matrix A A ℝ} {a b : ℝ} (hb : 0 ≤ b) (hF : ∀ x, envqRow W F x ≤ a)
    (hG : ∀ x, envqRow W G x ≤ b) (x : A) : envqRow W (fun I => F I * G I) x ≤ a * b := by
  refine (envq_wrow_mul_le hW0 hW F G x).trans ?_
  calc _ ≤ ∑ z, (∑ S, |moeb (fun I => F I x z) S| * W S x z) * b := Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (hG z) (Finset.sum_nonneg fun S _ => mul_nonneg (abs_nonneg _) (hW0 S x z))
    _ = envqRow W F x * b := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (hF x) hb

omit hW0 in
lemma envq_wrow_cut {B : Matrix A A ℝ} {b v : ℝ} (hv : 0 ≤ v) (hB : ∀ x, ∑ y, |B x y| ≤ b)
    (hBW : ∀ x y, B x y ≠ 0 → W {x, y} x y ≤ v) (x : A) : envqRow W (fun I => cutMat I B) x ≤ v * b := by
  unfold envqRow
  simp_rw [envq_moeb_cut]
  refine le_trans (Finset.sum_le_sum fun y _ => ?_)
    ((Finset.mul_sum Finset.univ (fun y => |B x y|) v).symm.le.trans (mul_le_mul_of_nonneg_left (hB x) hv))
  rw [Finset.sum_eq_single ({x, y} : Finset A) (fun S _ hS => by rw [ite_eq_right (Ne.symm hS)]; simp)
    (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
  by_cases h : B x y = 0
  · simp [h]
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hBW x y h) (abs_nonneg _)

include hW in
/-- A solution of `X = -F - F X` is at most twice as large as `F`. -/
lemma envq_wrow_solve {F X : Finset A → Matrix A A ℝ} {a : ℝ} (ha : a ≤ 1 / 2) (hF : ∀ x, envqRow W F x ≤ a)
    (hX : ∀ I, X I = -F I - F I * X I) (x : A) : envqRow W X x ≤ 2 * a := by
  obtain ⟨x₀, -, hx₀⟩ := Finset.exists_max_image Finset.univ (envqRow W X) ⟨x, Finset.mem_univ _⟩
  have h1 : envqRow W X x₀ ≤ envqRow W F x₀ + envqRow W (fun I => F I * X I) x₀ := by
    unfold envqRow
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun S _ => ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hW0 S x₀ y)
    have e1 : moeb (fun I => X I x₀ y) S =
        -moeb (fun I => F I x₀ y) S - moeb (fun I => (F I * X I) x₀ y) S := by
      unfold moeb
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun I _ => ?_
      have e2 := congrFun (congrFun (hX I) x₀) y
      rw [Matrix.sub_apply, Matrix.neg_apply] at e2
      change (-1 : ℝ) ^ (S \ I).card * X I x₀ y =
        -((-1 : ℝ) ^ (S \ I).card * F I x₀ y) - (-1 : ℝ) ^ (S \ I).card * (F I * X I) x₀ y
      rw [e2]; ring
    rw [e1]
    exact (abs_sub _ _).trans_eq (by rw [abs_neg])
  have hN := envq_wrow_nonneg hW0 X x₀
  have h2 := envq_wrow_mul hW0 hW hN hF (fun z => hx₀ z (Finset.mem_univ _)) x₀
  have h3 := hx₀ x (Finset.mem_univ _)
  have h4 := hF x₀
  nlinarith

end Row

/-! ### 3. The weight -/

/-- The set `S` is joined and contains both sites. -/
def envqGood {A : Type*} (r : A → A → Prop) (S : Finset A) (x y : A) : Prop := x ∈ S ∧ y ∈ S ∧ envqJoined r S

/-- `w ^ |S|` on good triples, `K` on all others. -/
noncomputable def envqW {A : Type*} (r : A → A → Prop) (w K : ℝ) (S : Finset A) (x y : A) : ℝ :=
  if envqGood r S x y then w ^ S.card else K

lemma envq_joined_union {A : Type*} {r : A → A → Prop} {S S' : Finset A} {z : A} (h : envqJoined r S)
    (h' : envqJoined r S') (hz : z ∈ S) (hz' : z ∈ S') : envqJoined r (S ∪ S') := by
  have m1 : ∀ {a b}, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ r a b) a b →
      Relation.ReflTransGen (fun a b => a ∈ S ∪ S' ∧ b ∈ S ∪ S' ∧ r a b) a b := fun hab =>
    Relation.ReflTransGen.mono (fun a b hh => ⟨Finset.mem_union_left _ hh.1, Finset.mem_union_left _ hh.2.1, hh.2.2⟩) _ _ hab
  have m2 : ∀ {a b}, Relation.ReflTransGen (fun a b => a ∈ S' ∧ b ∈ S' ∧ r a b) a b →
      Relation.ReflTransGen (fun a b => a ∈ S ∪ S' ∧ b ∈ S ∪ S' ∧ r a b) a b := fun hab =>
    Relation.ReflTransGen.mono (fun a b hh => ⟨Finset.mem_union_right _ hh.1, Finset.mem_union_right _ hh.2.1, hh.2.2⟩) _ _ hab
  intro a ha b hb
  have h1 : Relation.ReflTransGen (fun a b => a ∈ S ∪ S' ∧ b ∈ S ∪ S' ∧ r a b) a z := by
    rcases Finset.mem_union.mp ha with ha | ha
    · exact m1 (h a ha z hz)
    · exact m2 (h' a ha z hz')
  have h2 : Relation.ReflTransGen (fun a b => a ∈ S ∪ S' ∧ b ∈ S ∪ S' ∧ r a b) z b := by
    rcases Finset.mem_union.mp hb with hb | hb
    · exact m1 (h z hz b hb)
    · exact m2 (h' z hz' b hb)
  exact h1.trans h2

section Weight

variable {A : Type*} [Fintype A] {r : A → A → Prop} {w K : ℝ} (hw : 1 ≤ w) (hK : w ^ Fintype.card A ≤ K)

include hw hK

lemma envq_wt_one_le (S : Finset A) (x y : A) : 1 ≤ envqW r w K S x y := by
  unfold envqW
  split_ifs
  · exact one_le_pow₀ hw
  · exact (one_le_pow₀ hw).trans hK

lemma envq_wt_mul (S S' : Finset A) (x y z : A) :
    envqW r w K (S ∪ S') x y ≤ envqW r w K S x z * envqW r w K S' z y := by
  have hK1 : 1 ≤ K := (one_le_pow₀ hw).trans hK
  have hle : envqW r w K (S ∪ S') x y ≤ K := by
    unfold envqW
    split_ifs
    · exact (pow_le_pow_right₀ hw (Finset.card_le_univ _)).trans hK
    · exact le_rfl
  by_cases h1 : envqGood r S x z
  · by_cases h2 : envqGood r S' z y
    · have h3 : envqGood r (S ∪ S') x y := ⟨Finset.mem_union_left _ h1.1, Finset.mem_union_right _ h2.2.1,
        envq_joined_union h1.2.2 h2.2.2 h1.2.1 h2.1⟩
      simp only [envqW, h1, h2, h3, ite_true]
      rw [← pow_add]
      exact pow_le_pow_right₀ hw (Finset.card_union_le _ _)
    · refine hle.trans ?_
      have h3 := envq_wt_one_le (r := r) hw hK S x z
      have h4 : envqW r w K S' z y = K := by simp [envqW, h2]
      rw [h4]; exact le_mul_of_one_le_left (by linarith) h3
  · refine hle.trans ?_
    have h3 := envq_wt_one_le (r := r) hw hK S' z y
    have h4 : envqW r w K S x z = K := by simp [envqW, h1]
    rw [h4]; exact le_mul_of_one_le_right (by linarith) h3

end Weight

lemma envq_wt_pair {A : Type*} [Fintype A] {r : A → A → Prop} {w K : ℝ} (hw : 1 ≤ w) {x y : A}
    (h : r x y ∧ r y x) : envqW r w K {x, y} x y ≤ w ^ 2 := by
  have hx : x ∈ ({x, y} : Finset A) := Finset.mem_insert_self _ _
  have hy : y ∈ ({x, y} : Finset A) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have h1 : envqGood r {x, y} x y := by
    refine ⟨hx, hy, ?_⟩
    intro a ha b hb
    have key : ∀ c ∈ ({x, y} : Finset A), c = x ∨ c = y := fun c hc => by
      simpa using hc
    rcases key a ha with ha' | ha' <;> rcases key b hb with hb' | hb' <;> rw [ha', hb']
    · exact Relation.ReflTransGen.single ⟨hx, hy, h.1⟩
    · exact Relation.ReflTransGen.single ⟨hy, hx, h.2⟩
  simp only [envqW, h1, ite_true]
  exact pow_le_pow_right₀ hw Finset.card_le_two

/-- Reading a weighted row bound that holds for every large number on the bad triples. -/
lemma envq_wt_read {A : Type*} [Fintype A] {r : A → A → Prop} {w C : ℝ} (hw : 1 ≤ w) {F : Finset A → Matrix A A ℝ}
    (h : ∀ K : ℝ, w ^ Fintype.card A ≤ K → ∀ x, envqRow (envqW r w K) F x ≤ C) (S : Finset A) (x y : A) :
    |moeb (fun I => F I x y) S| ≤ C * (w ^ S.card)⁻¹ ∧
      (moeb (fun I => F I x y) S ≠ 0 → envqGood r S x y) := by
  have h1 : ∀ K : ℝ, w ^ Fintype.card A ≤ K → |moeb (fun I => F I x y) S| * envqW r w K S x y ≤ C := fun K hK => by
    have h0 : ∀ S x y, 0 ≤ envqW r w K S x y := fun S x y => zero_le_one.trans (envq_wt_one_le hw hK S x y)
    refine le_trans ?_ (h K hK x)
    unfold envqRow
    refine le_trans ?_ (Finset.single_le_sum (f := fun y => ∑ S, |moeb (fun I => F I x y) S| * envqW r w K S x y)
      (fun y _ => Finset.sum_nonneg fun S _ => mul_nonneg (abs_nonneg _) (h0 S x y)) (Finset.mem_univ y))
    exact Finset.single_le_sum (f := fun S => |moeb (fun I => F I x y) S| * envqW r w K S x y)
      (fun S _ => mul_nonneg (abs_nonneg _) (h0 S x y)) (Finset.mem_univ S)
  have hwS : 0 < w ^ S.card := pow_pos (by linarith) _
  have hgood : moeb (fun I => F I x y) S ≠ 0 → envqGood r S x y := by
    intro hne
    by_contra hbad
    have hpos := abs_pos.mpr hne
    have h2 := h1 (max (w ^ Fintype.card A) (C / |moeb (fun I => F I x y) S| + 1)) (le_max_left _ _)
    simp only [envqW, hbad, ite_false] at h2
    have h3 := (mul_le_mul_of_nonneg_left (le_max_right (w ^ Fintype.card A)
      (C / |moeb (fun I => F I x y) S| + 1)) hpos.le).trans h2
    rw [mul_add, mul_one, mul_div_cancel₀ _ hpos.ne'] at h3
    linarith
  refine ⟨?_, hgood⟩
  by_cases hne : moeb (fun I => F I x y) S = 0
  · have hC := h1 (w ^ Fintype.card A) le_rfl
    rw [hne, abs_zero, zero_mul] at hC
    rw [hne, abs_zero]; positivity
  · have h2 := h1 (w ^ Fintype.card A) le_rfl
    simp only [envqW, hgood hne, ite_true] at h2
    rwa [← div_eq_mul_inv, le_div_iff₀ hwS]

/-! ### 4. The two pieces -/

section Pieces

variable {A : Type*} [Fintype A] [inst : DecidableEq A] (r : A → A → Prop) (E B : Matrix A A ℝ)
    {w a b : ℝ} (hw : 1 ≤ w) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hE : ∀ x, ∑ y, |E x y| ≤ a) (hB : ∀ x, ∑ y, |B x y| ≤ b)
    (hEr : ∀ x y, E x y ≠ 0 → r x y ∧ r y x) (hBr : ∀ x y, B x y ≠ 0 → r x y ∧ r y x)
    (hwa : w ^ 2 * a ≤ 1 / 2)

include hw hE hEr hwa in
lemma envq_inv_row {K : ℝ} (hK : w ^ Fintype.card A ≤ K) (x : A) :
    envqRow (envqW r w K) (fun I => (1 + cutMat I E)⁻¹ - 1) x ≤ 2 * (w ^ 2 * a) := by
  obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have h0 : ∀ S x y, 0 ≤ envqW r w K S x y := fun S x y => zero_le_one.trans (envq_wt_one_le hw hK S x y)
  have ha1 : a < 1 := by nlinarith [one_le_pow₀ hw (n := 2)]
  have hu : ∀ I, IsUnit (1 + cutMat I E).det := fun I => secw_unit _ ha1 fun x =>
    (Finset.sum_le_sum fun y _ => by
      simp only [cutMat, Matrix.of_apply]
      split_ifs
      · exact le_rfl
      · simp).trans (hE x)
  refine envq_wrow_solve h0 (envq_wt_mul hw hK) hwa
    (envq_wrow_cut (by positivity) hE fun x y hxy => envq_wt_pair hw (hEr x y hxy)) (fun I => ?_) x
  have h1 := secw_ratio_eq (cutMat I E) 1 (hu I)
  simpa only [Matrix.mul_one] using h1

include hw hb0 hE hB hEr hBr hwa

theorem envq_ratio_piece (J : Finset A) (x y : A) :
    |moeb (fun I => (((1 + cutMat I E)⁻¹ - 1) * cutMat I B) x y) J| ≤ 2 * w ^ 4 * a * b * (w ^ J.card)⁻¹ ∧
      (moeb (fun I => (((1 + cutMat I E)⁻¹ - 1) * cutMat I B) x y) J ≠ 0 →
        x ∈ J ∧ y ∈ J ∧ envqJoined r J) := by
  refine envq_wt_read hw (F := fun I => ((1 + cutMat I E)⁻¹ - 1) * cutMat I B) (fun K hK x => ?_) J x y
  have h0 : ∀ S x y, 0 ≤ envqW r w K S x y := fun S x y => zero_le_one.trans (envq_wt_one_le hw hK S x y)
  refine (envq_wrow_mul h0 (envq_wt_mul hw hK) (b := w ^ 2 * b) (by positivity)
    (envq_inv_row r E hw hE hEr hwa hK)
    (envq_wrow_cut (by positivity) hB fun x y hxy => envq_wt_pair hw (hBr x y hxy)) x).trans (le_of_eq ?_)
  ring

omit hb0 in
include ha0 in
theorem envq_trace_piece (J : Finset A) :
    |moeb (fun I => (cutMat I B * ((1 + cutMat I E)⁻¹ - 1)).trace) J| ≤
        J.card * (2 * w ^ 4 * a * b * (w ^ J.card)⁻¹) ∧
      (moeb (fun I => (cutMat I B * ((1 + cutMat I E)⁻¹ - 1)).trace) J ≠ 0 →
        J.Nonempty ∧ envqJoined r J) := by
  have key : ∀ x y, |moeb (fun I => (cutMat I B * ((1 + cutMat I E)⁻¹ - 1)) x y) J| ≤
      2 * w ^ 4 * a * b * (w ^ J.card)⁻¹ ∧
      (moeb (fun I => (cutMat I B * ((1 + cutMat I E)⁻¹ - 1)) x y) J ≠ 0 → envqGood r J x y) := fun x y => by
    refine envq_wt_read hw (F := fun I => cutMat I B * ((1 + cutMat I E)⁻¹ - 1)) (fun K hK x => ?_) J x y
    have h0 : ∀ S x y, 0 ≤ envqW r w K S x y := fun S x y => zero_le_one.trans (envq_wt_one_le hw hK S x y)
    refine (envq_wrow_mul h0 (envq_wt_mul hw hK) (a := w ^ 2 * b) (by positivity)
      (envq_wrow_cut (by positivity) hB fun x y hxy => envq_wt_pair hw (hBr x y hxy))
      (envq_inv_row r E hw hE hEr hwa hK) x).trans (le_of_eq ?_)
    ring
  have hsum : moeb (fun I => (cutMat I B * ((1 + cutMat I E)⁻¹ - 1)).trace) J =
      ∑ x, moeb (fun I => (cutMat I B * ((1 + cutMat I E)⁻¹ - 1)) x x) J :=
    envq_moeb_sum Finset.univ (fun x I => (cutMat I B * ((1 + cutMat I E)⁻¹ - 1)) x x) J
  rw [hsum]
  constructor
  · rw [← Finset.sum_subset (Finset.subset_univ J) fun x _ hx => by_contra fun hne => hx ((key x x).2 hne).1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => (key x x).1).trans (le_of_eq ?_))
    rw [Finset.sum_const, nsmul_eq_mul]
  · intro hne
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have h1 := (key x x).2 hx
    exact ⟨⟨x, h1.1⟩, h1.2.2⟩

end Pieces

end PCMMassGap
