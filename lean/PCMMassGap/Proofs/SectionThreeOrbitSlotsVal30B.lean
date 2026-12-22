-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitSlotsVert30B
public import PCMMassGap.Proofs.SectionThreeOrbitSlotsOne30B
import Mathlib

/-!
# Section 3, the canonical orbit: triangular structure of the slots

`v1.tex` lines 1190-1216. The part of the slot `s` in its own coefficient is the substituted list. Later slots do not enter.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

section Values

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ : ℝ}

/-- The expansion of the anchored vertex with the chosen families. -/
lemma slt_chV_exp {h : ℕ} {l : CanonLists M σ} {B r : ℝ} {V : Fin 4 → Fam (Leg M.dim)} (hτ : 0 ≤ τ) (hr : 0 < r)
    (hV : VertexOrders M T fam spec (DI.diag L h l) τ B r V) {ζ : Leg M.dim → ℝ} (hζ : ∃ R : ℝ, ∀ x, |ζ x| ≤ R) :
    slt_O 5 fun g => aFun M T fam spec h l g ζ - ∑ i : Fin 4, g ^ ((i : ℕ) + 1) * ((V i).ev ζ).1 := by
  obtain ⟨R, hR⟩ := hζ
  have hS1 : 1 ≤ |R| + 1 := by linarith [abs_nonneg R]
  exact ⟨B * (|R| + 1) ^ 7, min 1 (r / (|R| + 1)), by positivity,
    hV.exp_fst hτ hr hS1 fun x => (hR x).trans (by linarith [le_abs_self R])⟩

/-- Homogeneous parts of the vertex coefficient of order `j + 1`. -/
lemma slt_vertex_deg (H : StepCtx M T L fam spec τ) (hσ : 0 ≤ σ) (h : ℕ) {j : Fin 4} {l l₀ : CanonLists M σ}
    (hlow : slt_low j l l₀) {B r B' r' : ℝ} {V V₀ : Fin 4 → Fam (Leg M.dim)} (hr : 0 < r) (hr' : 0 < r')
    (hV : VertexOrders M T fam spec (DI.diag L h l) τ B r V) (hV₀ : VertexOrders M T fam spec (DI.diag L h l₀) τ B' r' V₀)
    {n : ℕ} (hn : n ≤ 6) {ζ : Leg M.dim → ℝ} (hζ : ∃ R : ℝ, ∀ x, |ζ x| ≤ R) :
    (((V j).degF n).ev ζ).1 - (((V₀ j).degF n).ev ζ).1 = slt_lam fam h l j n ζ - slt_lam fam h l₀ j n ζ := by
  have hw : ∀ x, 1 ≤ lwt (d := M.dim) L τ 0 x := fun x => one_le_lwt L H.τ_pos.le 0 x
  have hsum : ∀ {l : CanonLists M σ} {B r : ℝ} {V : Fin 4 → Fam (Leg M.dim)},
      VertexOrders M T fam spec (DI.diag L h l) τ B r V → ∀ t : ℝ, ((V j).ev fun x => t * ζ x).1 =
        ∑ n ∈ Finset.range (6 + 1), t ^ n * (((V j).degF n).ev ζ).1 := fun {l B r V} hV t => by
    rw [Fam.degF_ev_sum (DI.diag L h l).hA hw (hV.norm j) (N := 6) (fun i _ => by have := (hV.len j i).1; have := j.2; omega)
      (scale_bdd hζ t), Prod.fst_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Fam.ev_smul_field (Fam.degF_homog _ _)]; rfl
  refine deg_unique (N := 6) (c := fun n => (((V j).degF n).ev ζ).1 - (((V₀ j).degF n).ev ζ).1)
    (d := fun n => slt_lam fam h l j n ζ - slt_lam fam h l₀ j n ζ) (fun t _ _ => ?_) hn
  have h1 := (slt_vertex H hσ h hlow (scale_bdd hζ t) (slt_chV_exp H.τ_pos.le hr hV (scale_bdd hζ t))
    (slt_chV_exp H.τ_pos.le hr' hV₀ (scale_bdd hζ t))).2
  rw [hsum hV, hsum hV₀] at h1
  simp only [slt_lam_smul, ← mul_sub] at h1
  simp only [mul_sub, Finset.sum_sub_distrib] at h1 ⊢
  exact h1

lemma slt_ext_bdd {d : ℕ} {Y : CLeg d → ℝ} (hY : ∃ R : ℝ, ∀ y, |Y y| ≤ R) : ∃ R : ℝ, ∀ x, |slt_ext Y x| ≤ R := by
  obtain ⟨R, hR⟩ := hY
  refine ⟨|R|, fun x => ?_⟩
  cases x with
  | inl y => exact (hR y).trans (le_abs_self R)
  | inr x => change |(0 : ℝ)| ≤ _; rw [abs_zero]; exact abs_nonneg R

/-- **Change of the lists of order `j + 1` or more.** If the leading parts above the degree `d` do not change, then the part of degree `d` of the
coefficient of `g ^ (j + 1)` changes by the leading part of degree `d` without fluctuation. -/
theorem slt_pkd_sub (H : TorCtx M T L fam spec τ) (hσ : 7 * τ ≤ σ * L) (h : ℕ) {j : Fin 4} {l l₀ : CanonLists M σ}
    (hlow : slt_low j l l₀) {d : ℕ} (hd : d ≤ j + 3)
    (hup : ∀ n, d < n → ∀ ζ : Leg M.dim → ℝ, slt_lam fam h l j n ζ = slt_lam fam h l₀ j n ζ) {Y : CLeg M.dim → ℝ}
    (hY : ∃ R : ℝ, ∀ y, |Y y| ≤ R) :
    Pkd T fam spec τ h l (j + 1) d Y - Pkd T fam spec τ h l₀ (j + 1) d Y =
      slt_lam fam h l j d (slt_ext Y) - slt_lam fam h l₀ j d (slt_ext Y) := by
  classical
  have hσ0 := sigma_nonneg_of H.toStepCtx hσ
  have hτ := H.τ_pos
  have hj3 : (j : ℕ) + 3 ≤ 6 := by have := j.2; omega
  obtain ⟨B, r, hB, hr, _, hV⟩ := chV_spec H.toStepCtx hσ h l
  obtain ⟨B₀, r₀, hB₀, hr₀, _, hV₀⟩ := chV_spec H.toStepCtx hσ h l₀
  set V := chV T fam spec τ h l with hVdef
  set V₀ := chV T fam spec τ h l₀ with hV₀def
  obtain ⟨K, hK, hC⟩ := planeCov_le H.toStepCtx
  have hC0 := hC h 0 le_rfl (by norm_num)
  set C := planeCov (d := M.dim) fam h with hCdef
  have hb := vbound_zero hV
  have hb₀ := vbound_zero hV₀
  -- below `j` the families of `l₀` may be used
  let V' : Fin 4 → Fam (Leg M.dim) := fun i => if i < j then V₀ i else V i
  have hb' : VBound L 0 τ (B + B₀) V' := by
    refine ⟨le_rfl, fun i => ?_, fun i => ?_⟩
    · by_cases hi : i < j
      · rw [show V' i = V₀ i from ite_eq_left hi]; exact (hb₀.norm i).mono (by linarith)
      · rw [show V' i = V i from ite_eq_right hi]; exact (hb.norm i).mono (by linarith)
    · by_cases hi : i < j
      · rw [show V' i = V₀ i from ite_eq_left hi]; exact hb₀.len i
      · rw [show V' i = V i from ite_eq_right hi]; exact hb.len i
  have hjj : V' j = V j := ite_eq_right (lt_irrefl j)
  -- the difference of the coefficients is one contracted vertex
  have hdiff : ∀ {Y : CLeg M.dim → ℝ}, (∃ R : ℝ, ∀ y, |Y y| ≤ R) →
      Pk T fam spec τ h l (j + 1) Y - Pk T fam spec τ h l₀ (j + 1) Y =
        ∑ n ∈ Finset.range (d + 1), (((slt_one L C ((V j).degF n)).ev Y).1 - ((slt_one L C ((V₀ j).degF n)).ev Y).1) :=
      fun {Y} hY => by
    have h1 : Pk T fam spec τ h l (j + 1) Y = ((kFam L C V' (j + 1)).ev Y).1 :=
      kFam_unique H l hK h hC0 hC0 (planeCov_fst h) (planeCov_fst h) hB (by positivity) hb hb' (fun i ζ hζ => by
        by_cases hi : i < j
        · rw [show V' i = V₀ i from ite_eq_left hi]
          exact (slt_vertex H.toStepCtx hσ0 h hlow hζ (slt_chV_exp hτ.le hr hV hζ) (slt_chV_exp hτ.le hr₀ hV₀ hζ)).1 i hi
        · rw [show V' i = V i from ite_eq_right hi]) _ hY
    have h2 := slt_pick hτ hK hC0 hb' hb₀ (j := j) (fun i hi => ite_eq_left hi) hY
    rw [h1]
    change ((kFam L C V' (j + 1)).ev Y).1 - ((kFam L C V₀ (j + 1)).ev Y).1 = _
    rw [h2, hjj]
    -- decomposition into homogeneous parts
    have hs : ∀ {W : Fin 4 → Fam (Leg M.dim)} {B : ℝ}, VBound L 0 τ B W → ((slt_one L C (W j)).ev Y).1 =
        ∑ n ∈ Finset.range (6 + 1), ((slt_one L C ((W j).degF n)).ev Y).1 := fun {W B} hW => by
      obtain ⟨b, hb⟩ := slt_one_norm H.toStepCtx h (j := j) (hW.norm j) fun i => (hW.len j i).1
      have hsm : Summable ((slt_one L C (W j)).term Y) := Fam.summable_term_deg le_rfl (fun y => one_le_cwt le_rfl y) hb (N := 6)
        (fun i _ => by
          have e1 := length_cPart_add_fPart ((W j).m i)
          have e2 := (hW.len j i).1
          change (cPart ((W j).m i)).length ≤ 6
          omega) hY
      rw [slt_one_sum L C (N := 6) (fun i => by have := (hW.len j i).1; omega) hsm, Prod.fst_sum]
    rw [hs hb, hs hb₀, ← Finset.sum_sub_distrib]
    symm
    refine Finset.sum_subset (fun n hn => Finset.mem_range.mpr (by have := Finset.mem_range.mp hn; omega)) fun n hn hnd => ?_
    have hn6 : n ≤ 6 := by have := Finset.mem_range.mp hn; omega
    have hdn : d < n := by by_contra hc; exact hnd (Finset.mem_range.mpr (by omega))
    rw [sub_eq_zero]
    refine slt_one_congr H l h (j := j) (Fam.degF_normLe (hb.norm j) n) (Fam.degF_normLe (hb₀.norm j) n) (fun i => hb.len j i.1)
      (fun i => hb₀.len j i.1) (fun ζ hζ => ?_) hY
    have h3 := slt_vertex_deg H.toStepCtx hσ0 h hlow hr hr₀ hV hV₀ hn6 hζ
    rw [hup n hdn ζ, sub_self] at h3
    exact sub_eq_zero.mp h3
  -- powers of the field
  let u : (Fin 4 → Fam (Leg M.dim)) → ℕ → ℕ → ℝ := fun W n m => (((slt_one L C ((W j).degF n)).degF m).ev Y).1
  have hu : ∀ {W : Fin 4 → Fam (Leg M.dim)} {B : ℝ}, VBound L 0 τ B W → ∀ (n : ℕ) (t : ℝ),
      ((slt_one L C ((W j).degF n)).ev fun y => t * Y y).1 = ∑ m ∈ Finset.range ((j : ℕ) + 1 + 2 + 1), t ^ m * u W n m :=
      fun {W B} hW n t => by
    obtain ⟨b, hb⟩ := slt_one_norm H.toStepCtx h (j := j) (Fam.degF_normLe (hW.norm j) n) fun i => (hW.len j i.1).1
    rw [Fam.degF_ev_sum le_rfl (fun y => one_le_cwt le_rfl y) hb (N := (j : ℕ) + 1 + 2) (fun i _ => by
      have e1 := length_cPart_add_fPart ((W j).m i.1)
      have e2 := (hW.len j i.1).1
      change (cPart ((W j).m i.1)).length ≤ _
      omega) (scale_bdd hY t), Prod.fst_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fam.ev_smul_field (Fam.degF_homog _ _)]; rfl
  have hfin := deg_unique (N := (j : ℕ) + 1 + 2)
    (c := fun m => Pkd T fam spec τ h l (j + 1) m Y - Pkd T fam spec τ h l₀ (j + 1) m Y)
    (d := fun m => ∑ n ∈ Finset.range (d + 1), (u V n m - u V₀ n m)) (fun t _ _ => by
      have h1 := hdiff (scale_bdd hY t)
      rw [pk_eq_sum H.toStepCtx hσ h l _ (scale_bdd hY t), pk_eq_sum H.toStepCtx hσ h l₀ _ (scale_bdd hY t)] at h1
      simp only [pkd_smul, hu hb, hu hb₀] at h1
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum] at h1 ⊢
      rw [h1, Finset.sum_comm (s := Finset.range (d + 1)), Finset.sum_comm (s := Finset.range (d + 1))]) (n := d) (by omega)
  rw [hfin]
  have htop : ∀ W : Fin 4 → Fam (Leg M.dim), u W d d = (((W j).degF d).ev (slt_ext Y)).1 := fun W =>
    congrArg Prod.fst (slt_one_top L C (Fam.degF_homog (W j) d) Y)
  have hbel : ∀ (W : Fin 4 → Fam (Leg M.dim)), ∀ n < d, u W n d = 0 := fun W n hn =>
    congrArg Prod.fst (slt_one_above L C (Fam.degF_homog (W j) n) hn Y)
  rw [Finset.sum_eq_single d (fun n hn hne => by
      have hlt : n < d := by have := Finset.mem_range.mp hn; omega
      rw [hbel V n hlt, hbel V₀ n hlt, sub_zero]) fun hn => absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hn, htop, htop]
  exact slt_vertex_deg H.toStepCtx hσ0 h hlow hr hr₀ hV hV₀ (hd.trans hj3) (slt_ext_bdd hY)

/-! ### The seven slots -/

omit [NeZero L] in
lemma slt_lc_zero (h : ℕ) {n : ℕ} (ζ : Leg M.dim → ℝ) : slt_lc fam h (weightedL1Zero : ColorList M n σ) ζ = 0 := by
  unfold slt_lc
  refine Finset.sum_eq_zero fun p _ => ?_
  have : ∀ q, (weightedL1Zero : ColorList M n σ).coeff q = 0 := fun q => rfl
  simp only [this, zero_mul, tsum_zero]

omit [NeZero L] in
lemma slt_lq_zero (h : ℕ) (ζ : Leg M.dim → ℝ) : slt_lq fam h (weightedL1Zero : FullQuadCoeffSpace σ) ζ = 0 := by
  unfold slt_lq
  refine Finset.sum_eq_zero fun p _ => ?_
  have : ∀ q, (weightedL1Zero : FullQuadCoeffSpace σ).coeff q = 0 := fun q => rfl
  simp only [this, zero_mul, tsum_zero]

/-- **Triangular structure.** The coefficient of the slot `s` is its value with the slots from `s` on set to zero, plus the substituted list
of the slot `s`. Later slots do not enter. -/
theorem slt_val_proof (H : TorCtx M T L fam spec τ) (hσ : 7 * τ ≤ σ * L) (h : ℕ) (l : CanonLists M σ) {Y : CLeg M.dim → ℝ}
    (hY : ∃ R : ℝ, ∀ y, |Y y| ≤ R) :
    Pkd T fam spec τ h l 2 4 Y = Pkd T fam spec τ h (slt_cut 0 l) 2 4 Y + slt_col fam h l.P4 Y ∧
    Pkd T fam spec τ h l 2 2 Y = Pkd T fam spec τ h (slt_cut 1 l) 2 2 Y + slt_qua fam h l.I2 Y ∧
    Pkd T fam spec τ h l 3 5 Y = Pkd T fam spec τ h (slt_cut 2 l) 3 5 Y + slt_col fam h l.P5 Y ∧
    Pkd T fam spec τ h l 3 3 Y = Pkd T fam spec τ h (slt_cut 3 l) 3 3 Y + slt_col fam h l.I3 Y ∧
    Pkd T fam spec τ h l 4 6 Y = Pkd T fam spec τ h (slt_cut 4 l) 4 6 Y + slt_col fam h l.P6 Y ∧
    Pkd T fam spec τ h l 4 4 Y = Pkd T fam spec τ h (slt_cut 5 l) 4 4 Y + slt_col fam h l.I4 Y ∧
    Pkd T fam spec τ h l 4 2 Y = Pkd T fam spec τ h (slt_cut 6 l) 4 2 Y + slt_qua fam h l.J2 Y := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := slt_pkd_sub (l := l) (l₀ := slt_cut 0 l) H hσ h (j := 1) ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      (d := 4) (by decide) (fun n hn ζ => by
        have : ∀ l : CanonLists M σ, slt_lam fam h l 1 n ζ = 0 := fun l => by
          unfold slt_lam; simp [show n ≠ 4 by omega, show n ≠ 2 by omega]
        rw [this, this]) hY
    have e1 : slt_lam fam h l 1 4 (slt_ext Y) = slt_col fam h l.P4 Y := by unfold slt_lam; simp [slt_lc_ext]
    have e2 : slt_lam fam h (slt_cut 0 l) 1 4 (slt_ext Y) = 0 := by unfold slt_lam slt_cut; simp [slt_lc_zero]
    rw [e1, e2, sub_zero] at h1
    exact sub_eq_iff_eq_add'.mp h1
  · have h1 := slt_pkd_sub (l := l) (l₀ := slt_cut 1 l) H hσ h (j := 1) ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      (d := 2) (by decide) (fun n hn ζ => by unfold slt_lam slt_cut; simp [show n ≠ 2 by omega]) hY
    have e1 : slt_lam fam h l 1 2 (slt_ext Y) = slt_qua fam h l.I2 Y := by unfold slt_lam; simp [slt_lq_ext]
    have e2 : slt_lam fam h (slt_cut 1 l) 1 2 (slt_ext Y) = 0 := by unfold slt_lam slt_cut; simp [slt_lq_zero]
    rw [e1, e2, sub_zero] at h1
    exact sub_eq_iff_eq_add'.mp h1
  · have h1 := slt_pkd_sub (l := l) (l₀ := slt_cut 2 l) H hσ h (j := 2)
      ⟨fun _ => ⟨by simp [slt_cut], by simp [slt_cut]⟩, fun h => absurd h (by decide)⟩ (d := 5) (by decide) (fun n hn ζ => by
        have : ∀ l : CanonLists M σ, slt_lam fam h l 2 n ζ = 0 := fun l => by
          unfold slt_lam; simp [show n ≠ 5 by omega, show n ≠ 3 by omega]
        rw [this, this]) hY
    have e1 : slt_lam fam h l 2 5 (slt_ext Y) = slt_col fam h l.P5 Y := by unfold slt_lam; simp [slt_lc_ext]
    have e2 : slt_lam fam h (slt_cut 2 l) 2 5 (slt_ext Y) = 0 := by unfold slt_lam slt_cut; simp [slt_lc_zero]
    rw [e1, e2, sub_zero] at h1
    exact sub_eq_iff_eq_add'.mp h1
  · have h1 := slt_pkd_sub (l := l) (l₀ := slt_cut 3 l) H hσ h (j := 2)
      ⟨fun _ => ⟨by simp [slt_cut], by simp [slt_cut]⟩, fun h => absurd h (by decide)⟩ (d := 3) (by decide)
      (fun n hn ζ => by unfold slt_lam slt_cut; simp [show n ≠ 3 by omega]) hY
    have e1 : slt_lam fam h l 2 3 (slt_ext Y) = slt_col fam h l.I3 Y := by unfold slt_lam; simp [slt_lc_ext]
    have e2 : slt_lam fam h (slt_cut 3 l) 2 3 (slt_ext Y) = 0 := by unfold slt_lam slt_cut; simp [slt_lc_zero]
    rw [e1, e2, sub_zero] at h1
    exact sub_eq_iff_eq_add'.mp h1
  · have h1 := slt_pkd_sub (l := l) (l₀ := slt_cut 4 l) H hσ h (j := 3)
      ⟨fun _ => ⟨by simp [slt_cut], by simp [slt_cut]⟩, fun _ => ⟨by simp [slt_cut], by simp [slt_cut]⟩⟩ (d := 6) (by decide)
      (fun n hn ζ => by
        have : ∀ l : CanonLists M σ, slt_lam fam h l 3 n ζ = 0 := fun l => by
          unfold slt_lam; simp [show n ≠ 6 by omega, show n ≠ 4 by omega, show n ≠ 2 by omega]
        rw [this, this]) hY
    have e1 : slt_lam fam h l 3 6 (slt_ext Y) = slt_col fam h l.P6 Y := by unfold slt_lam; simp [slt_lc_ext]
    have e2 : slt_lam fam h (slt_cut 4 l) 3 6 (slt_ext Y) = 0 := by unfold slt_lam slt_cut; simp [slt_lc_zero]
    rw [e1, e2, sub_zero] at h1
    exact sub_eq_iff_eq_add'.mp h1
  · have h1 := slt_pkd_sub (l := l) (l₀ := slt_cut 5 l) H hσ h (j := 3)
      ⟨fun _ => ⟨by simp [slt_cut], by simp [slt_cut]⟩, fun _ => ⟨by simp [slt_cut], by simp [slt_cut]⟩⟩ (d := 4) (by decide)
      (fun n hn ζ => by unfold slt_lam slt_cut; simp [show n ≠ 4 by omega, show n ≠ 2 by omega]) hY
    have e1 : slt_lam fam h l 3 4 (slt_ext Y) = slt_col fam h l.I4 Y := by unfold slt_lam; simp [slt_lc_ext]
    have e2 : slt_lam fam h (slt_cut 5 l) 3 4 (slt_ext Y) = 0 := by unfold slt_lam slt_cut; simp [slt_lc_zero]
    rw [e1, e2, sub_zero] at h1
    exact sub_eq_iff_eq_add'.mp h1
  · have h1 := slt_pkd_sub (l := l) (l₀ := slt_cut 6 l) H hσ h (j := 3)
      ⟨fun _ => ⟨by simp [slt_cut], by simp [slt_cut]⟩, fun _ => ⟨by simp [slt_cut], by simp [slt_cut]⟩⟩ (d := 2) (by decide)
      (fun n hn ζ => by unfold slt_lam slt_cut; simp [show n ≠ 2 by omega]) hY
    have e1 : slt_lam fam h l 3 2 (slt_ext Y) = slt_qua fam h l.J2 Y := by unfold slt_lam; simp [slt_lq_ext]
    have e2 : slt_lam fam h (slt_cut 6 l) 3 2 (slt_ext Y) = 0 := by unfold slt_lam slt_cut; simp [slt_lq_zero]
    rw [e1, e2, sub_zero] at h1
    exact sub_eq_iff_eq_add'.mp h1

end Values

end PCMMassGap
