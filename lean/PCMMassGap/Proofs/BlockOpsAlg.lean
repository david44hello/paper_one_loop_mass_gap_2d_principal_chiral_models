-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.BlockOpsData

/-!
# Block operators, part 5: the algebra of `[SharpO4, Lemma 4.2]`

One block transformation at a fixed block size. The coefficients are arbitrary elements of the kernel ring with the relations of part 4. No
norm enters. A prime marks the next depth.

* `Am c₀ ℓ = (√c₀ I, ℓ)`, `X = A d`.
* `nM = A β̃ T A'*`: the fine part of `M`.
* `νM = (I - A' β̃' A'*, s c β' A'*)`: the operator `N`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Filter

namespace BKer

variable {ι κ μ : Type*}

/-! ### Sampling of matrices -/

lemma up_cst (L : ℕ) (r : ℝ) : up L (cst r) = cst r := by
  by_cases hL : L = 0
  · subst hL; simp [up]
  ext x
  by_cases hx : ∃ y, pos L y = x
  · obtain ⟨y, rfl⟩ := hx
    rw [up_pos hL, cst_apply, cst_apply]
    have h : pos L y = 0 ↔ y = 0 := by
      constructor
      · intro h; exact @pos_injective L ⟨hL⟩ _ _ (h.trans (pos_zero L).symm)
      · intro h; rw [h, pos_zero]
    simp only [h]
  · rw [up_off hL _ fun y hy => hx ⟨y, hy⟩, cst_apply, ite_eq_right]
    exact fun h => hx ⟨0, by rw [pos_zero, h]⟩

lemma map_up_mul [Fintype κ] (L : ℕ) (M : Matrix ι κ BKer) (N : Matrix κ μ BKer) : (M * N).map (up L) = M.map (up L) * N.map (up L) :=
  Matrix.map_mul

lemma map_up_conjTranspose (L : ℕ) (M : Matrix ι κ BKer) : (M.map (up L))ᴴ = (Mᴴ).map (up L) := by
  ext1 i j; simp

lemma map_up_smul (L : ℕ) (f : BKer) (M : Matrix ι κ BKer) : (f • M).map (up L) = up L f • M.map (up L) := by
  ext1 i j; simp

lemma dn_map_up_mul [Fintype κ] (L : ℕ) (M : Matrix ι κ BKer) (N : Matrix κ μ BKer) :
    (M.map (up L) * N).map (dn L) = M * N.map (dn L) := by
  ext1 i j; simp [Matrix.mul_apply, map_sum, dn_up_mul]

lemma dn_map_mul_up [Fintype κ] (L : ℕ) (M : Matrix ι κ BKer) (N : Matrix κ μ BKer) :
    (M * N.map (up L)).map (dn L) = M.map (dn L) * N := by
  ext1 i j; simp [Matrix.mul_apply, map_sum, dn_mul_up]

lemma dn_smul_up (L : ℕ) (f : BKer) (M : Matrix ι κ BKer) : (f • M.map (up L)).map (dn L) = dn L f • M := by
  ext1 i j; simp [dn_mul_up]

lemma dn_cst_smul (L : ℕ) (r : ℝ) (M : Matrix ι κ BKer) : (cst r • M).map (dn L) = cst r • M.map (dn L) := by
  ext1 i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← dn_up_mul, up_cst]

lemma dn_map_add (L : ℕ) (M N : Matrix ι κ BKer) : (M + N).map (dn L) = M.map (dn L) + N.map (dn L) := by
  ext1 i j; simp

/-! ### The operators -/

/-- `A = (√c₀ I, ℓ)`. -/
noncomputable def Am (c0 : ℝ) (ell : Matrix (Fin 2) (Fin 2) BKer) : Matrix (Fin 4) (Fin 2) BKer :=
  Matrix.of ![![cst (Real.sqrt c0), 0], ![0, cst (Real.sqrt c0)], ![ell 0 0, ell 0 1], ![ell 1 0, ell 1 1]]

lemma Am_star_mul {c0 : ℝ} (hc : 0 ≤ c0) (ell : Matrix (Fin 2) (Fin 2) BKer) :
    (Am c0 ell)ᴴ * Am c0 ell = cst c0 • (1 : Matrix (Fin 2) (Fin 2) BKer) + ellᴴ * ell := by
  have h : cst (Real.sqrt c0) * cst (Real.sqrt c0) = cst c0 := by rw [← cst_mul, Real.mul_self_sqrt hc]
  ext1 i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two, Am, h, add_assoc]

variable {L : ℕ} {c0 : ℝ} {q K K' π z η s : BKer} {lam lam' : ℝ}
  {b β bt βt b' β' bt' βt' τ : Matrix (Fin 2) (Fin 2) BKer} {A A' : Matrix (Fin 4) (Fin 2) BKer}

/-- The fine part of `M`. -/
noncomputable def nM (L : ℕ) (A : Matrix (Fin 4) (Fin 2) BKer) (βt τ : Matrix (Fin 2) (Fin 2) BKer) (A' : Matrix (Fin 4) (Fin 2) BKer) :
    Matrix (Fin 4) (Fin 4) BKer := A * (βt * (τ * (A'ᴴ).map (up L)))

/-- The first four rows of `N`. -/
noncomputable def ν1 (A' : Matrix (Fin 4) (Fin 2) BKer) (βt' : Matrix (Fin 2) (Fin 2) BKer) : Matrix (Fin 4) (Fin 4) BKer :=
  1 - A' * (βt' * A'ᴴ)

/-- The last row of `N`. -/
noncomputable def ν2 (s : BKer) (β' : Matrix (Fin 2) (Fin 2) BKer) (A' : Matrix (Fin 4) (Fin 2) BKer) : Matrix (Fin 1) (Fin 4) BKer :=
  s • (Cm * (β' * A'ᴴ))

/-- The operator `N`. -/
noncomputable def νM (s : BKer) (β' βt' : Matrix (Fin 2) (Fin 2) BKer) (A' : Matrix (Fin 4) (Fin 2) BKer) : Matrix (Fin 5) (Fin 4) BKer :=
  Matrix.of fun i j => Fin.lastCases (motive := fun _ => BKer) (ν2 s β' A' 0 j) (fun i => ν1 A' βt' i j) i

lemma νM_last (j : Fin 4) : νM s β' βt' A' (Fin.last 4) j = ν2 s β' A' 0 j := by
  simp only [νM, Matrix.of_apply, Fin.lastCases_last]

lemma νM_castSucc (i j : Fin 4) : νM s β' βt' A' (Fin.castSucc i) j = ν1 A' βt' i j := by
  simp only [νM, Matrix.of_apply, Fin.lastCases_castSucc]

lemma νM_star_mul : (νM s β' βt' A')ᴴ * νM s β' βt' A' = (ν1 A' βt')ᴴ * ν1 A' βt' + (ν2 s β' A')ᴴ * ν2 s β' A' := by
  ext1 i j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc, Fin.sum_univ_one]
  simp only [Matrix.conjTranspose_apply, νM_last, νM_castSucc]

/-- The curl term does not change the current: `β̃ b d = d`. -/
lemma dressed_d (hβ : β * b = 1) (hbt : bt * βt = 1) (hβt : βt = β + cst lam • (β * Cmᴴ * (Cm * β))) : bt * Dm = b * Dm := by
  have h1 : βt * (b * Dm) = Dm := by
    rw [hβt, Matrix.add_mul, Matrix.smul_mul, ← Matrix.mul_assoc β b, hβ, Matrix.one_mul, Matrix.mul_assoc (β * Cmᴴ),
      Matrix.mul_assoc Cm, ← Matrix.mul_assoc β b, hβ, Matrix.one_mul, Cm_mul_Dm, Matrix.mul_zero, smul_zero, add_zero]
  calc bt * Dm = bt * (βt * (b * Dm)) := by rw [h1]
    _ = _ := by rw [← Matrix.mul_assoc, hbt, Matrix.one_mul]

/-- `X* X = K`. -/
lemma X_star_X (hA : Aᴴ * A = bt) (hd : bt * Dm = b * Dm) (hK : Dmᴴ * (b * Dm) = K • (1 : Matrix (Fin 1) (Fin 1) BKer)) :
    (A * Dm)ᴴ * (A * Dm) = K • (1 : Matrix (Fin 1) (Fin 1) BKer) := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hA, hd, hK]

/-- `(4.9)`, fine part: `M X' = X P`. -/
lemma M_X' (hA' : A'ᴴ * A' = bt') (hd : bt * Dm = b * Dm) (hd' : bt' * Dm = b' * Dm) (hβt : βt * bt = 1)
    (hτ : τ * (b' * Dm).map (up L) = π • (b * Dm)) : nM L A βt τ A' * (A' * Dm).map (up L) = π • (A * Dm) := by
  have h1 : (A'ᴴ).map (up L) * (A' * Dm).map (up L) = (b' * Dm).map (up L) := by
    rw [← map_up_mul, ← Matrix.mul_assoc, hA', hd']
  rw [nM, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, h1, hτ, Matrix.mul_smul, Matrix.mul_smul, ← hd, ← Matrix.mul_assoc βt,
    hβt, Matrix.one_mul]

/-- `(4.8)`, the part on the fine field: `M* X = X'* Q`. -/
lemma M_star_X (hA : Aᴴ * A = bt) (hβt : βt * bt = 1) (hβts : βtᴴ = βt) (hτ : Dmᴴ * τ = star q • (Dmᴴ).map (up L)) :
    (nM L A βt τ A')ᴴ * (A * Dm) = q • (A' * Dm).map (up L) := by
  have h1 : τᴴ * Dm = q • Dm.map (up L) := by
    have h2 := congrArg Matrix.conjTranspose hτ
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul, star_star, map_up_conjTranspose,
      Matrix.conjTranspose_conjTranspose] at h2
  rw [nM, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, map_up_conjTranspose,
    Matrix.conjTranspose_conjTranspose, hβts, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hA, Matrix.mul_assoc, ← Matrix.mul_assoc βt,
    hβt, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_smul, map_up_mul]

/-- `(4.10)`: `N X' = 0`. -/
lemma N_X' (hA' : A'ᴴ * A' = bt') (hd' : bt' * Dm = b' * Dm) (hβt' : βt' * bt' = 1) (hβ' : β' * b' = 1) :
    νM s β' βt' A' * (A' * Dm) = 0 := by
  have h1 : ν1 A' βt' * (A' * Dm) = 0 := by
    rw [ν1, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc A'ᴴ, hA', ← Matrix.mul_assoc βt', hβt',
      Matrix.one_mul, sub_self]
  have h2 : ν2 s β' A' * (A' * Dm) = 0 := by
    rw [ν2, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc A'ᴴ, hA', hd', ← Matrix.mul_assoc β', hβ',
      Matrix.one_mul, Cm_mul_Dm, smul_zero]
  ext1 i j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · have h3 := congrFun (congrFun h2 0) j
    rw [Matrix.mul_apply] at h3 ⊢
    simp only [νM_last]; exact h3
  · have h3 := congrFun (congrFun h1 i) j
    rw [Matrix.mul_apply] at h3 ⊢
    simp only [νM_castSucc]; exact h3

/-- `(4.7)`: `M* M + N* N = I`. -/
lemma M_star_M (hA : Aᴴ * A = bt) (hA' : A'ᴴ * A' = bt') (hβtl : βt * bt = 1) (hβt'l : βt' * bt' = 1)
    (hβs : βᴴ = β) (hβs' : β'ᴴ = β')
    (hβt : βt = β + cst lam • (β * Cmᴴ * (Cm * β))) (hβt' : βt' = β' + cst lam' • (β' * Cmᴴ * (Cm * β')))
    (hz : Cm * (β * τ) = z • (Cm * β').map (up L))
    (hη : β' - (τᴴ * (β * τ)).map (dn L) - Dm * Dmᴴ = η • (β' * Cmᴴ * (Cm * β')))
    (hs : star s = s) (hss : s * s = η + cst lam' - cst lam * dn L (star z * z)) :
    ((nM L A βt τ A')ᴴ * nM L A βt τ A').map (dn L) + A' * Dm * (A' * Dm)ᴴ + (νM s β' βt' A')ᴴ * νM s β' βt' A' = 1 := by
  have sym1 : ∀ {γ : Matrix (Fin 2) (Fin 2) BKer} (r : ℝ), γᴴ = γ →
      (γ + cst r • (γ * Cmᴴ * (Cm * γ)))ᴴ = γ + cst r • (γ * Cmᴴ * (Cm * γ)) := fun {γ} r hγ => by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hγ, star_cst, Matrix.mul_assoc]
  have hβts : βtᴴ = βt := by rw [hβt]; exact sym1 lam hβs
  have hβts' : βt'ᴴ = βt' := by rw [hβt']; exact sym1 lam' hβs'
  set G := β' * Cmᴴ * (Cm * β') with hG
  -- the fine part
  have h1 : (nM L A βt τ A')ᴴ * nM L A βt τ A' = A'.map (up L) * ((τᴴ * (βt * τ)) * (A'ᴴ).map (up L)) := by
    rw [nM, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, map_up_conjTranspose,
      Matrix.conjTranspose_conjTranspose, hβts]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Aᴴ, hA, ← Matrix.mul_assoc βt bt, hβtl, Matrix.one_mul]
  have h2 : τᴴ * (βt * τ) = τᴴ * (β * τ) + cst lam • ((star z * z) • G.map (up L)) := by
    have h3 : (Cm * (β * τ))ᴴ * (Cm * (β * τ)) = (star z * z) • G.map (up L) := by
      rw [hz, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, map_up_conjTranspose, ← map_up_mul,
        Matrix.conjTranspose_mul, hβs']
    rw [← h3, hβt, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hβs]
    simp only [Matrix.mul_assoc]
  have h4 : ((nM L A βt τ A')ᴴ * nM L A βt τ A').map (dn L) =
      A' * ((β' - Dm * Dmᴴ - η • G + (cst lam * dn L (star z * z)) • G) * A'ᴴ) := by
    rw [h1, dn_map_up_mul, dn_map_mul_up, h2, dn_map_add, dn_cst_smul, dn_smul_up, smul_smul, ← hη]
    congr 2; abel
  -- the coarse part
  have h5 : (ν1 A' βt')ᴴ * ν1 A' βt' = 1 - A' * (βt' * A'ᴴ) := by
    have h6 : (ν1 A' βt')ᴴ = ν1 A' βt' := by
      rw [ν1, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hβts', Matrix.mul_assoc]
    have h7 : A' * (βt' * A'ᴴ) * (A' * (βt' * A'ᴴ)) = A' * (βt' * A'ᴴ) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc A'ᴴ, hA', ← Matrix.mul_assoc βt' bt', hβt'l, Matrix.one_mul]
    rw [h6, ν1, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, h7, sub_self, sub_zero]
  have h8 : (ν2 s β' A')ᴴ * ν2 s β' A' = A' * ((s * s) • G * A'ᴴ) := by
    rw [ν2, Matrix.conjTranspose_smul, hs, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hβs', Matrix.smul_mul, Matrix.mul_smul, hG]
    simp only [Matrix.mul_assoc]
  have h9 : A' * Dm * (A' * Dm)ᴴ = A' * (Dm * Dmᴴ * A'ᴴ) := by
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [νM_star_mul, h4, h5, h8, h9, hss, hβt']
  have h10 : (β' - Dm * Dmᴴ - η • G + (cst lam * dn L (star z * z)) • G) + Dm * Dmᴴ +
      (η + cst lam' - cst lam * dn L (star z * z)) • G - (β' + cst lam' • G) = 0 := by
    rw [sub_smul, add_smul]; abel
  have h11 := congrArg (fun M => A' * (M * A'ᴴ)) h10
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.zero_mul, Matrix.mul_zero] at h11 ⊢
  rw [← sub_eq_zero, ← h11]; abel

end BKer

end PCMMassGap
