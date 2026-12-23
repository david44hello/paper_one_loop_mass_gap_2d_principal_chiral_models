-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactChartSim30B
import Mathlib

/-!
# Section 3, the gas of one step: two charts of one lattice region give a local similarity

The first chart is `y ↦ s₁ (y + o₁)` on the torus of side `m`, the second is `y ↦ s₂ (y + o₂)` on the torus of side
`m'`. With `m' = m` this contains the translations and the turns, with trivial turns and translations the change
of the period.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

/-! ### 1. Charts -/

/-- Chart of the coarse torus: a translation followed by a turn. -/
def exa_cc (n : ℕ) (s : Fin 8) (o y : LatticeSite) : TorusSite n := coarseTurn n s (projTorus n (latAdd y o))

/-- The diameter of `W` is less than a quarter of the period. -/
def exa_Small (n : ℕ) (W : Finset LatticeSite) : Prop := ∀ a ∈ W, ∀ b ∈ W, 4 * latDistNat a b + 8 ≤ n

lemma exa_sq_add (h : Fin 8) (a b : LatticeSite) : squareSym h (latAdd a b) = latAdd (squareSym h a) (squareSym h b) := by
  fin_cases h <;> refine Prod.ext ?_ ?_ <;> simp only [squareSym, latAdd] <;> ring

lemma exa_sub_norm (h : Fin 8) (a b : LatticeSite) :
    latDistNat (squareSym h (latAdd b (latNeg a))) (0, 0) = latDistNat a b := by
  have h1 : ((latDistNat (squareSym h (latAdd b (latNeg a))) (0, 0) : ℕ) : ℤ) = ((latDistNat a b : ℕ) : ℤ) := by
    rw [latDistNat_cast, latDistNat_cast]
    simp only [sub_zero, vac_sym_norm]
    simp only [latAdd, latNeg]
    rw [abs_sub_comm a.1, abs_sub_comm a.2]
    simp only [sub_eq_add_neg]
  exact_mod_cast h1

lemma exa_shift_eq (h : Fin 8) (a b o : LatticeSite) : squareSym h (latAdd b o) =
    latAdd (squareSym h (latAdd a o)) (squareSym h (latAdd b (latNeg a))) := by
  rw [← exa_sq_add]
  congr 1
  refine Prod.ext ?_ ?_ <;> simp only [latAdd, latNeg] <;> ring

lemma exa_cc_inj {n : ℕ} {s : Fin 8} {o a b : LatticeSite} (h : 4 * latDistNat a b + 8 ≤ n)
    (hab : exa_cc n s o a = exa_cc n s o b) : a = b := by
  have h1 : projTorus n (latAdd a o) = projTorus n (latAdd b o) := (vac_turn (0 : ZMod n) s).injective hab
  have h2 := projTorus_inj h1 (by
    have : latDistNat (latAdd a o) (latAdd b o) = latDistNat a b := by unfold latDistNat latAdd; simp
    omega)
  refine Prod.ext ?_ ?_
  · have := congrArg Prod.fst h2; simp only [latAdd] at this; linarith
  · have := congrArg Prod.snd h2; simp only [latAdd] at this; linarith

lemma exa_cc_dist {n : ℕ} [NeZero n] {s : Fin 8} {o a b : LatticeSite} (h : 4 * latDistNat a b + 8 ≤ n) :
    torusSiteDist n (exa_cc n s o a) (exa_cc n s o b) = latDistNat a b := by
  unfold exa_cc
  rw [exa_Sim.exa_dist_turnC]
  have h1 := exa_shift_eq 0 a b o
  simp only [exa_sq_zero] at h1
  have h2 := exa_sub_norm 0 a b
  rw [exa_sq_zero] at h2
  rw [h1, exa_dist_proj (by omega), h2]

section Chart

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m m' : ℕ) [NeZero m] [NeZero m'] (W : Finset LatticeSite)
  (s₁ s₂ : Fin 8) (o₁ o₂ : LatticeSite)

/-- The turn between the two charts. -/
def exa_chS : Fin 8 := vac_mul s₂ (vac_inv s₁)

/-- The coarse map between the two charts. -/
noncomputable def exa_chC (Y : TorusSite m) : TorusSite m' :=
  if h : ∃ y ∈ W, exa_cc m s₁ o₁ y = Y then exa_cc m' s₂ o₂ h.choose else 0

/-- Offset of a fine site in its block. -/
noncomputable def exa_off {n L : ℕ} [NeZero n] [NeZero L] (x : TorusSite (n * L)) : Fin L × Fin L :=
  (vac_exists_pt x).choose

lemma exa_off_spec {n L : ℕ} [NeZero n] [NeZero L] (x : TorusSite (n * L)) :
    x = vac_pt n L (blockOfFine n L x) (exa_off x) := (vac_exists_pt x).choose_spec

/-- The fine map between the two charts. -/
noncomputable def exa_chF (x : TorusSite (m * 𝒟.L)) : TorusSite (m' * 𝒟.L) :=
  vac_pt m' 𝒟.L (exa_chC m m' W s₁ s₂ o₁ o₂ (blockOfFine m 𝒟.L x)) (vac_blk (exa_chS s₁ s₂) (exa_off x))

variable {𝒟 m m' W s₁ s₂ o₁ o₂}

lemma exa_chF_pt (Y : TorusSite m) (p : Fin 𝒟.L × Fin 𝒟.L) : exa_chF 𝒟 m m' W s₁ s₂ o₁ o₂ (vac_pt m 𝒟.L Y p) =
    vac_pt m' 𝒟.L (exa_chC m m' W s₁ s₂ o₁ o₂ Y) (vac_blk (exa_chS s₁ s₂) p) := by
  have h1 := exa_off_spec (vac_pt m 𝒟.L Y p)
  rw [vac_blockOf_pt] at h1
  unfold exa_chF
  rw [vac_blockOf_pt, ← exa_pt_inj h1]

variable (hW : exa_Small m W) (hW' : exa_Small m' W)

include hW in
lemma exa_chC_cc {a : LatticeSite} (ha : a ∈ W) :
    exa_chC m m' W s₁ s₂ o₁ o₂ (exa_cc m s₁ o₁ a) = exa_cc m' s₂ o₂ a := by
  have h : ∃ y ∈ W, exa_cc m s₁ o₁ y = exa_cc m s₁ o₁ a := ⟨a, ha, rfl⟩
  unfold exa_chC
  rw [dite_eq_left h, exa_cc_inj (hW _ h.choose_spec.1 _ ha) h.choose_spec.2]

/-- The turn that a row with index `g` sees. -/
def exa_chH (s₁ g : Fin 8) : Fin 8 := vac_mul (vac_inv g) s₁

lemma exa_turn_calc (s₁ s₂ g : Fin 8) :
    vac_mul (vac_inv (vac_mul (exa_chS s₁ s₂) g)) s₂ = exa_chH s₁ g ∧
      vac_mul (vac_inv (vac_mul (exa_chS s₁ s₂) g)) (exa_chS s₁ s₂) = vac_inv g := by
  unfold exa_chS exa_chH
  revert s₁ s₂ g; decide

lemma exa_cc_turn {n : ℕ} [NeZero n] (k s : Fin 8) (o a : LatticeSite) :
    coarseTurn n k (exa_cc n s o a) = projTorus n (squareSym (vac_mul k s) (latAdd a o)) := by
  unfold exa_cc
  rw [StepModel.vac_coarse_mul, vac_proj_sym]
  rfl

include hW in
/-- Coarse sites in row coordinates. -/
lemma exa_rcC {g : Fin 8} {Y : TorusSite m} {a : LatticeSite} (ha : a ∈ W) (h : coarseTurn m g Y = exa_cc m s₁ o₁ a) :
    Y = projTorus m (squareSym (exa_chH s₁ g) (latAdd a o₁)) ∧
      exa_rowC (exa_chS s₁ s₂) (exa_chC m m' W s₁ s₂ o₁ o₂) g Y =
        projTorus m' (squareSym (exa_chH s₁ g) (latAdd a o₂)) := by
  constructor
  · rw [exa_chH, ← exa_cc_turn, ← h]
    exact ((vac_turn (0 : ZMod m) g).symm_apply_apply Y).symm
  · unfold exa_rowC
    rw [h, exa_chC_cc hW ha]
    change coarseTurn m' (vac_inv (vac_mul (exa_chS s₁ s₂) g)) (exa_cc m' s₂ o₂ a) = _
    rw [exa_cc_turn, (exa_turn_calc s₁ s₂ g).1]

include hW in
/-- Fine sites in row coordinates. -/
lemma exa_rcF {g : Fin 8} {y : TorusSite (m * 𝒟.L)} {a : LatticeSite} (ha : a ∈ W)
    (h : blockOfFine m 𝒟.L (fineTurn m 𝒟.L g y) = exa_cc m s₁ o₁ a) :
    ∃ q, y = vac_pt m 𝒟.L (projTorus m (squareSym (exa_chH s₁ g) (latAdd a o₁))) q ∧
      exa_rowF (exa_chS s₁ s₂) (exa_chF 𝒟 m m' W s₁ s₂ o₁ o₂) g y =
        vac_pt m' 𝒟.L (projTorus m' (squareSym (exa_chH s₁ g) (latAdd a o₂))) q := by
  refine ⟨vac_blk (vac_inv g) (exa_off (fineTurn m 𝒟.L g y)), ?_, ?_⟩
  · have h1 : y = fineTurn m 𝒟.L (vac_inv g) (fineTurn m 𝒟.L g y) :=
      ((vac_turn ((𝒟.L - 1 : ℕ) : ZMod (m * 𝒟.L)) g).symm_apply_apply y).symm
    conv_lhs => rw [h1, exa_off_spec (fineTurn m 𝒟.L g y), h, vac_fineTurn_pt, exa_cc_turn]
    rfl
  · unfold exa_rowF
    change fineTurn m' 𝒟.L (vac_inv (vac_mul (exa_chS s₁ s₂) g)) (exa_chF 𝒟 m m' W s₁ s₂ o₁ o₂ (fineTurn m 𝒟.L g y)) = _
    unfold exa_chF
    rw [h, exa_chC_cc hW ha, vac_fineTurn_pt, exa_blk_mul, exa_cc_turn, (exa_turn_calc s₁ s₂ g).1,
      (exa_turn_calc s₁ s₂ g).2]

/-- Two sites with small coordinates and the same image are equal. -/
lemma exa_proj_half {n : ℕ} {D z : LatticeSite} (hD : exa_half n D) (hz : 4 * latDistNat z (0, 0) ≤ n) (hn : 0 < n)
    (h : projTorus n D = projTorus n z) : D = z := by
  have h5 : latDistNat z (0, 0) = z.1.natAbs + z.2.natAbs := by unfold latDistNat; simp
  have key : ∀ a b : ℤ, ((a : ℤ) : ZMod n) = (b : ZMod n) → 2 * a.natAbs ≤ n → 4 * b.natAbs ≤ n → a = b := by
    intro a b hab h1 h2
    have h3 : (n : ℤ) ∣ a - b := (ZMod.intCast_eq_intCast_iff_dvd_sub b a n).mp hab.symm
    have h4 : a - b = 0 := Int.eq_zero_of_abs_lt_dvd h3 (by rw [Int.abs_eq_natAbs]; omega)
    linarith
  exact Prod.ext (key _ _ (congrArg Prod.fst h) hD.1 (by omega)) (key _ _ (congrArg Prod.snd h) hD.2 (by omega))

variable (h𝒟 : exa_Scales 𝒟) (hm : 64 * 𝒟.R ≤ m) (hm' : 64 * 𝒟.R ≤ m') (he : exa_e 𝒟 ≤ 𝒟.R)
  (B : Finset (TorusSite m)) (Rad : ℕ) (hreg : ∀ Y, exa_reg B Rad Y → ∃ a ∈ W, exa_cc m s₁ o₁ a = Y)

/-- **The local similarity between two charts.** -/
noncomputable def exa_chartSim : exa_Sim 𝒟 m m' :=
  have h0 : ∀ Y, (∃ b ∈ B, torusSiteDist m b Y + 0 * exa_e 𝒟 ≤ Rad) → ∃ a ∈ W, exa_cc m s₁ o₁ a = Y := by
    rintro Y ⟨b, hb, h⟩
    exact hreg Y ⟨b, hb, by rwa [zero_mul] at h⟩
  have hdd : ∀ (g : Fin 8) {a b : LatticeSite}, a ∈ W → b ∈ W →
      4 * latDistNat (squareSym (exa_chH s₁ g) (latAdd b (latNeg a))) (0, 0) + 8 ≤ m := fun g a b ha hb => by
    rw [exa_sub_norm]; exact hW a ha b hb
  have hdd' : ∀ (g : Fin 8) {a b : LatticeSite}, a ∈ W → b ∈ W →
      4 * latDistNat (squareSym (exa_chH s₁ g) (latAdd b (latNeg a))) (0, 0) + 8 ≤ m' := fun g a b ha hb => by
    rw [exa_sub_norm]; exact hW' a ha b hb
  have hkr := h𝒟.kr'
  have hRg := h𝒟.R_ge
  have hLp : 0 < 𝒟.L := NeZero.pos _
  have hmL : m ≤ m * 𝒟.L := Nat.le_mul_of_pos_right m hLp
  have hmL' : m' ≤ m' * 𝒟.L := Nat.le_mul_of_pos_right m' hLp
  have hcoarse : ∀ k : ℕ, 𝒟.model.cut (𝒟.L * k) → k ≤ kernelRange 𝒟.R := fun k hk => by
    have h1 : (𝒟.L : ℝ) * k ≤ kernelRange 𝒟.R := hk
    have h2 : 𝒟.L * k ≤ kernelRange 𝒟.R := by exact_mod_cast h1
    exact (Nat.le_mul_of_pos_left k hLp).trans h2
  { s := exa_chS s₁ s₂
    F := exa_chF 𝒟 m m' W s₁ s₂ o₁ o₂
    C := exa_chC m m' W s₁ s₂ o₁ o₂
    In := fun k Y => ∃ b ∈ B, torusSiteDist m b Y + k * exa_e 𝒟 ≤ Rad
    sc := h𝒟
    per := hm
    per' := hm'
    mono := by
      rintro k Y ⟨b, hb, h⟩
      exact ⟨b, hb, by rw [Nat.add_mul] at h; omega⟩
    step := by
      rintro k Y Z ⟨b, hb, h⟩ hd
      have := torusSiteDist_triangle m b Y Z
      exact ⟨b, hb, by rw [Nat.add_mul, one_mul] at h; omega⟩
    pt := fun {Y} _ p => exa_chF_pt Y p
    injC := by
      intro X Y hX hY h
      obtain ⟨a, ha, rfl⟩ := h0 X hX
      obtain ⟨b, hb, rfl⟩ := h0 Y hY
      rw [exa_chC_cc hW ha, exa_chC_cc hW hb] at h
      rw [exa_cc_inj (hW' a ha b hb) h]
    surjC := by
      rintro X Y' ⟨b, hb, h⟩ hd
      obtain ⟨a, ha, rfl⟩ := hreg X ⟨b, hb, by omega⟩
      rw [exa_chC_cc hW ha] at hd ⊢
      set Y'' := (vac_turn (0 : ZMod m') s₂).symm Y' with hY''
      have hY' : Y' = coarseTurn m' s₂ Y'' := ((vac_turn (0 : ZMod m') s₂).apply_symm_apply Y').symm
      obtain ⟨v, hv, hvd⟩ := exists_torMap_eq (projTorus m' (latAdd a o₂)) Y''
      have hd2 : latDistNat v (0, 0) = torusSiteDist m' (exa_cc m' s₂ o₂ a) Y' := by
        rw [hvd, hY']; unfold exa_cc; rw [exa_Sim.exa_dist_turnC]
      have hcc : exa_cc m' s₂ o₂ (latAdd a v) = Y' := by
        rw [hY', ← hv]
        unfold exa_cc torMap
        congr 1
        refine Prod.ext ?_ ?_ <;> simp [projTorus, latAdd] <;> ring
      have hav : latDistNat a (latAdd a v) = latDistNat v (0, 0) := by unfold latDistNat latAdd; simp
      have hve : latDistNat v (0, 0) ≤ 𝒟.R := by omega
      have h1 : torusSiteDist m (exa_cc m s₁ o₁ a) (exa_cc m s₁ o₁ (latAdd a v)) = latDistNat v (0, 0) := by
        rw [exa_cc_dist (by omega), hav]
      obtain ⟨c, hc, hcY⟩ := hreg (exa_cc m s₁ o₁ (latAdd a v)) ⟨b, hb, by
        have := torusSiteDist_triangle m b (exa_cc m s₁ o₁ a) (exa_cc m s₁ o₁ (latAdd a v))
        omega⟩
      have hcv : c = latAdd a v := by
        have h2 : projTorus m (latAdd c o₁) = projTorus m (latAdd (latAdd a v) o₁) :=
          (vac_turn (0 : ZMod m) s₁).injective hcY
        have h3 := hW a ha c hc
        have h4 := latDistNat_triangle c a (latAdd a v)
        rw [latDistNat_symm c a] at h4
        have h5 := projTorus_inj h2 (by
          have : latDistNat (latAdd c o₁) (latAdd (latAdd a v) o₁) = latDistNat c (latAdd a v) := by
            unfold latDistNat latAdd; simp
          omega)
        refine Prod.ext ?_ ?_
        · have := congrArg Prod.fst h5; simp only [latAdd] at this ⊢; linarith
        · have := congrArg Prod.snd h5; simp only [latAdd] at this ⊢; linarith
      subst hcv
      exact ⟨exa_cc m s₁ o₁ (latAdd a v), by rw [exa_chC_cc hW hc, hcc], by rw [h1, hd2]⟩
    distF := by
      intro x y hx hy
      obtain ⟨a, ha, hax⟩ := h0 _ hx
      obtain ⟨b, hb, hby⟩ := h0 _ hy
      obtain ⟨q₁, h1, h2⟩ := exa_rcF (𝒟 := 𝒟) (m' := m') (s₂ := s₂) (o₂ := o₂) hW (g := 0) (y := x) ha hax.symm
      obtain ⟨q₂, h3, h4⟩ := exa_rcF (𝒟 := 𝒟) (m' := m') (s₂ := s₂) (o₂ := o₂) hW (g := 0) (y := y) hb hby.symm
      rw [exa_shift_eq _ a b] at h3 h4
      have h5 : ∀ x : TorusSite (m * 𝒟.L), exa_chF 𝒟 m m' W s₁ s₂ o₁ o₂ x =
          fineTurn m' 𝒟.L (vac_mul (exa_chS s₁ s₂) 0) (exa_rowF (exa_chS s₁ s₂) (exa_chF 𝒟 m m' W s₁ s₂ o₁ o₂) 0 x) :=
        fun x => ((vac_turn ((𝒟.L - 1 : ℕ) : ZMod (m' * 𝒟.L)) (vac_mul (exa_chS s₁ s₂) 0)).apply_symm_apply _).symm
      rw [h5 x, h5 y, exa_Sim.exa_dist_turnF, h2, h4, exa_dist_pt (hdd' 0 ha hb)]
      conv_rhs => rw [h1, h3]
      rw [exa_dist_pt (hdd 0 ha hb)]
    distC := by
      intro X Y hX hY
      obtain ⟨a, ha, rfl⟩ := h0 X hX
      obtain ⟨b, hb, rfl⟩ := h0 Y hY
      rw [exa_chC_cc hW ha, exa_chC_cc hW hb, exa_cc_dist (hW' a ha b hb), exa_cc_dist (hW a ha b hb)]
    addF := by
      intro g y z hy hz h1 h2
      obtain ⟨a, ha, hay⟩ := h0 _ hy
      obtain ⟨b, hb, hbz⟩ := h0 _ hz
      obtain ⟨q₁, e1, e2⟩ := exa_rcF (𝒟 := 𝒟) (m' := m') (s₂ := s₂) (o₂ := o₂) hW ha hay.symm
      obtain ⟨q₂, e3, e4⟩ := exa_rcF (𝒟 := 𝒟) (m' := m') (s₂ := s₂) (o₂ := o₂) hW hb hbz.symm
      have h5 : exa_chF 𝒟 m m' W s₁ s₂ o₁ o₂ (fineTurn m 𝒟.L g (y + projTorus (m * 𝒟.L) z)) =
          fineTurn m' 𝒟.L (vac_mul (exa_chS s₁ s₂) g) (exa_rowF (exa_chS s₁ s₂) (exa_chF 𝒟 m m' W s₁ s₂ o₁ o₂) g
            (y + projTorus (m * 𝒟.L) z)) :=
        ((vac_turn ((𝒟.L - 1 : ℕ) : ZMod (m' * 𝒟.L)) (vac_mul (exa_chS s₁ s₂) g)).apply_symm_apply _).symm
      rw [h5]
      congr 1
      rw [e2, e4]
      rw [exa_shift_eq _ a b] at e3 ⊢
      set c₁ := squareSym (exa_chH s₁ g) (latAdd a o₁)
      set c₂ := squareSym (exa_chH s₁ g) (latAdd a o₂)
      set d := squareSym (exa_chH s₁ g) (latAdd b (latNeg a))
      have hproj : ∀ (n : ℕ) (u v : LatticeSite), projTorus n (latAdd u v) = projTorus n u + projTorus n v := fun n u v => by
        refine Prod.ext ?_ ?_ <;> simp [projTorus, latAdd]
      have hDz : exa_disp 𝒟.L q₁ d q₂ = z := by
        refine exa_proj_half (exa_disp_half (hdd g ha hb) q₁ q₂) h1 (by omega) ?_
        rw [← exa_pt_proj, exa_zeta0_disp 𝒟.L c₁ d q₁ q₂, hproj, exa_pt_proj, ← e1] at e3
        exact (add_left_cancel e3).symm
      rw [← exa_pt_proj, exa_zeta0_disp 𝒟.L c₂ d q₁ q₂, hproj, exa_pt_proj, hDz]
    addC := by
      intro g Y z hy hz h1 h2
      obtain ⟨a, ha, hay⟩ := h0 _ hy
      obtain ⟨b, hb, hbz⟩ := h0 _ hz
      obtain ⟨e1, e2⟩ := exa_rcC (m' := m') (s₂ := s₂) (o₂ := o₂) hW ha hay.symm
      obtain ⟨e3, e4⟩ := exa_rcC (m' := m') (s₂ := s₂) (o₂ := o₂) hW hb hbz.symm
      have h5 : exa_chC m m' W s₁ s₂ o₁ o₂ (coarseTurn m g (Y + projTorus m z)) =
          coarseTurn m' (vac_mul (exa_chS s₁ s₂) g) (exa_rowC (exa_chS s₁ s₂) (exa_chC m m' W s₁ s₂ o₁ o₂) g
            (Y + projTorus m z)) :=
        ((vac_turn (0 : ZMod m') (vac_mul (exa_chS s₁ s₂) g)).apply_symm_apply _).symm
      rw [h5]
      congr 1
      rw [e2, e4]
      rw [exa_shift_eq _ a b] at e3 ⊢
      set c₁ := squareSym (exa_chH s₁ g) (latAdd a o₁)
      set d := squareSym (exa_chH s₁ g) (latAdd b (latNeg a)) with hd
      have hproj : ∀ (n : ℕ) (u v : LatticeSite), projTorus n (latAdd u v) = projTorus n u + projTorus n v := fun n u v => by
        refine Prod.ext ?_ ?_ <;> simp [projTorus, latAdd]
      have hDz : d = z := by
        have h6 := hdd g ha hb
        rw [← hd] at h6
        have h7 : latDistNat d (0, 0) = d.1.natAbs + d.2.natAbs := by unfold latDistNat; simp
        refine exa_proj_half ⟨by omega, by omega⟩ h1 (by omega) ?_
        rw [hproj, ← e1] at e3
        exact (add_left_cancel e3).symm
      rw [hproj, hDz]
    kX := by
      intro g i y₀ y hy hz
      obtain ⟨a, ha, hay⟩ := h0 _ hy
      obtain ⟨b, hb, hbz⟩ := h0 _ hz
      obtain ⟨q₁, e1, e2⟩ := exa_rcF (𝒟 := 𝒟) (m' := m') (s₂ := s₂) (o₂ := o₂) hW ha hay.symm
      obtain ⟨q₂, e3, e4⟩ := exa_rcF (𝒟 := 𝒟) (m' := m') (s₂ := s₂) (o₂ := o₂) hW hb hbz.symm
      rw [exa_shift_eq _ a b] at e3 e4
      rw [e2, e4]
      conv_lhs => rw [e1, e3]
      exact (exa_kerX_val h𝒟 hm (cut := 𝒟.model.cut) (ρ := kernelRange 𝒟.R) (by omega)
        (fun k hk => by exact_mod_cast (show (k : ℝ) ≤ kernelRange 𝒟.R from hk)) i _ _ (hdd g ha hb) q₁ q₂).trans
        (exa_kerX_val h𝒟 hm' (cut := 𝒟.model.cut) (ρ := kernelRange 𝒟.R) (by omega)
        (fun k hk => by exact_mod_cast (show (k : ℝ) ≤ kernelRange 𝒟.R from hk)) i _ _ (hdd' g ha hb) q₁ q₂).symm
    kX' := by
      intro g i Y₀ Y hy hz
      obtain ⟨a, ha, hay⟩ := h0 _ hy
      obtain ⟨b, hb, hbz⟩ := h0 _ hz
      obtain ⟨e1, e2⟩ := exa_rcC (m' := m') (s₂ := s₂) (o₂ := o₂) hW ha hay.symm
      obtain ⟨e3, e4⟩ := exa_rcC (m' := m') (s₂ := s₂) (o₂ := o₂) hW hb hbz.symm
      rw [exa_shift_eq _ a b] at e3 e4
      rw [e2, e4]
      conv_lhs => rw [e1, e3]
      exact (exa_kerX'_val h𝒟 (cut := 𝒟.model.cut) (ρ := kernelRange 𝒟.R) (by omega) hcoarse i _ _
        (hdd g ha hb)).trans (exa_kerX'_val h𝒟 (cut := 𝒟.model.cut) (ρ := kernelRange 𝒟.R) (by omega) hcoarse i _ _
        (hdd' g ha hb)).symm
    kMf := by
      intro g i j y Y hy hz
      obtain ⟨a, ha, hay⟩ := h0 _ hy
      obtain ⟨b, hb, hbz⟩ := h0 _ hz
      obtain ⟨q₁, e1, e2⟩ := exa_rcF (𝒟 := 𝒟) (m' := m') (s₂ := s₂) (o₂ := o₂) hW ha hay.symm
      obtain ⟨e3, e4⟩ := exa_rcC (m' := m') (s₂ := s₂) (o₂ := o₂) hW hb hbz.symm
      rw [exa_shift_eq _ a b] at e3 e4
      rw [e2, e4]
      conv_lhs => rw [e1, e3]
      exact (exa_kerMf_val h𝒟 hm i j _ _ (hdd g ha hb) q₁).trans (exa_kerMf_val h𝒟 hm' i j _ _ (hdd' g ha hb) q₁).symm
    kMc := by
      intro g j Y₀ Y hy hz
      obtain ⟨a, ha, hay⟩ := h0 _ hy
      obtain ⟨b, hb, hbz⟩ := h0 _ hz
      obtain ⟨e1, e2⟩ := exa_rcC (m' := m') (s₂ := s₂) (o₂ := o₂) hW ha hay.symm
      obtain ⟨e3, e4⟩ := exa_rcC (m' := m') (s₂ := s₂) (o₂ := o₂) hW hb hbz.symm
      rw [exa_shift_eq _ a b] at e3 e4
      rw [e2, e4]
      conv_lhs => rw [e1, e3]
      exact (exa_kerMc_val h𝒟 (ρ := kernelRange 𝒟.R) (by omega) hcoarse j _ _ (hdd g ha hb)).trans
        (exa_kerMc_val h𝒟 (ρ := kernelRange 𝒟.R) (by omega) hcoarse j _ _ (hdd' g ha hb)).symm
    prec := by
      intro x y hx hy
      obtain ⟨x, rfl⟩ := (vac_turn ((𝒟.L - 1 : ℕ) : ZMod (m * 𝒟.L)) s₁).surjective x
      obtain ⟨y, rfl⟩ := (vac_turn ((𝒟.L - 1 : ℕ) : ZMod (m * 𝒟.L)) s₁).surjective y
      obtain ⟨a, ha, hax⟩ := h0 _ hx
      obtain ⟨b, hb, hby⟩ := h0 _ hy
      obtain ⟨q₁, e1, e2⟩ := exa_rcF (𝒟 := 𝒟) (m' := m') (s₂ := s₂) (o₂ := o₂) hW ha hax.symm
      obtain ⟨q₂, e3, e4⟩ := exa_rcF (𝒟 := 𝒟) (m' := m') (s₂ := s₂) (o₂ := o₂) hW hb hby.symm
      rw [exa_shift_eq _ a b] at e3 e4
      have h5 : ∀ x : TorusSite (m * 𝒟.L), exa_chF 𝒟 m m' W s₁ s₂ o₁ o₂ (fineTurn m 𝒟.L s₁ x) =
          fineTurn m' 𝒟.L (vac_mul (exa_chS s₁ s₂) s₁) (exa_rowF (exa_chS s₁ s₂) (exa_chF 𝒟 m m' W s₁ s₂ o₁ o₂) s₁ x) :=
        fun x => ((vac_turn ((𝒟.L - 1 : ℕ) : ZMod (m' * 𝒟.L)) (vac_mul (exa_chS s₁ s₂) s₁)).apply_symm_apply _).symm
      change 𝒟.prec m (fineTurn m 𝒟.L s₁ x) (fineTurn m 𝒟.L s₁ y) = 𝒟.prec m'
        (exa_chF 𝒟 m m' W s₁ s₂ o₁ o₂ (fineTurn m 𝒟.L s₁ x)) (exa_chF 𝒟 m m' W s₁ s₂ o₁ o₂ (fineTurn m 𝒟.L s₁ y))
      rw [h5, h5, e2, e4]
      unfold GasData.prec
      rw [vac_cutPrec_turn h𝒟.L_ge, vac_cutPrec_turn h𝒟.L_ge]
      conv_lhs => rw [e1, e3]
      exact (exa_prec_val h𝒟 hm _ _ (hdd s₁ ha hb) q₁ q₂).trans (exa_prec_val h𝒟 hm' _ _ (hdd' s₁ ha hb) q₁ q₂).symm }

end Chart

end PCMMassGap
