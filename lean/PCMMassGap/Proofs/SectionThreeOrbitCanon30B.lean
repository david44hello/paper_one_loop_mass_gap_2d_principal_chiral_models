-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitInvP30B
import Mathlib

/-!
# Section 3, the canonical orbit: the canonical coefficients

`Pk h l k` is the coefficient of `g ^ k` of the anchored logarithm on `ℤ²`, for the depth `h` and the lists `l`. It does not depend on
the families that represent the vertex (`pk_eq`). A family for a pair of depths represents both coefficients. `Pkd` is the part of
degree `d` in the coarse field.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-! ### 1. Exchange of the two components -/

namespace Fam

variable {Λ : Type} {A B : ℝ} {w : Λ → ℝ}

/-- Exchange of the two components. -/
def sw (P : Fam Λ) : Fam Λ := ⟨P.ι, fun i => (P.a i).swap, P.m⟩

lemma sw_ev {P : Fam Λ} {ζ : Λ → ℝ} (hs : Summable (P.term ζ)) : P.sw.ev ζ = (P.ev ζ).swap := by
  have h1 := hs.hasSum
  have h2 : HasSum (fun i => (P.term ζ i).swap) (P.ev ζ).swap :=
    (h1.map (AddMonoidHom.snd ℝ ℝ) continuous_snd).prodMk (h1.map (AddMonoidHom.fst ℝ ℝ) continuous_fst)
  exact h2.tsum_eq

lemma pairNorm_swap (x : RPair) : pairNorm A x.swap = pairNorm A x := by
  unfold pairNorm
  rw [Prod.norm_def, Prod.norm_def, max_comm, Prod.fst_swap, Prod.snd_swap, abs_sub_comm]

lemma sw_normLe {P : Fam Λ} (h : P.NormLe A w B) : P.sw.NormLe A w B := fun S => by
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (h S)
  change pairNorm A (P.a i).swap * _ = _
  rw [pairNorm_swap]; rfl

end Fam

lemma kFam_sw {d : ℕ} (L : ℕ) (C : FLeg d → FLeg d → RPair) (V : Fin 4 → Fam (Leg d)) (k : ℕ) :
    kFam L (fun x y => (C x y).swap) (fun j => (V j).sw) k = (kFam L C V k).sw := by
  have hconn : ∀ {r : ℕ} (l : Fin (r + 1) → List (FLeg d)), conn (fun x y => (C x y).swap) l = (conn C l).swap :=
    fun l => (map_conn (RingEquiv.prodComm (R := ℝ) (S := ℝ)).toRingHom C l).symm
  have hprod : ∀ {n : ℕ} (f : Fin n → RPair), ∏ t, (f t).swap = (∏ t, f t).swap := fun f =>
    (map_prod (RingEquiv.prodComm (R := ℝ) (S := ℝ)).toRingHom f Finset.univ).symm
  have h1 : ∀ p : PickIdx, kPart L (fun x y => (C x y).swap) (fun j => (V j).sw) k p = (kPart L C V k p).sw := by
    intro p
    unfold kPart
    split_ifs
    · unfold connFam Fam.smul Fam.sw
      congr 1
      funext i
      change (pickWt p.1, pickWt p.1) * ((∏ t, ((V (p.2 t)).a (i.1 t)).swap) * _) = _
      rw [hprod, hconn]
      ext <;> rfl
    · unfold Fam.zero Fam.sw
      congr 1
      funext i; exact i.elim
  unfold kFam
  rw [funext h1]
  rfl

section Model

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ β : ℝ}

/-! ### 2. Independence of the families -/

lemma pairNorm_zero_le {A : ℝ} (hA : 0 ≤ A) (x : RPair) : pairNorm 0 x ≤ pairNorm A x := by
  unfold pairNorm; have := mul_nonneg hA (abs_nonneg (x.1 - x.2)); linarith

/-- The coefficient depends only on the values of the vertex coefficients. -/
lemma kFam_unique (H : TorCtx M T L fam spec τ) (l : CanonLists M σ) {K B₁ B₂ : ℝ} (hK : 1 ≤ K) (h : ℕ)
    {C₁ C₂ : FLeg M.dim → FLeg M.dim → RPair}
    (hC₁ : ∀ x y, pairNorm 0 (C₁ x y) ≤ K * Real.exp (-(τ / 2) * (latDist x.1 y.1 / L)))
    (hC₂ : ∀ x y, pairNorm 0 (C₂ x y) ≤ K * Real.exp (-(τ / 2) * (latDist x.1 y.1 / L)))
    (hC₁h : ∀ x y, (C₁ x y).1 = if x.2 = y.2 then fam.C_ker h x.1 y.1 else 0)
    (hC₂h : ∀ x y, (C₂ x y).1 = if x.2 = y.2 then fam.C_ker h x.1 y.1 else 0)
    {V₁ V₂ : Fin 4 → Fam (Leg M.dim)} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hV₁ : VBound L 0 τ B₁ V₁)
    (hV₂ : VBound L 0 τ B₂ V₂)
    (heq : ∀ j (ζ : Leg M.dim → ℝ), (∃ R : ℝ, ∀ x, |ζ x| ≤ R) → ((V₁ j).ev ζ).1 = ((V₂ j).ev ζ).1) (k : ℕ)
    {Y : CLeg M.dim → ℝ} (hY : ∃ R : ℝ, ∀ y, |Y y| ≤ R) :
    ((kFam L C₁ V₁ k).ev Y).1 = ((kFam L C₂ V₂ k).ev Y).1 := by
  obtain ⟨R, hR⟩ := hY
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR (0, ⟨0, M.dim_pos⟩))
  obtain ⟨b₁, c₁, hb₁, hc₁, h₁⟩ := exists_torus_coef_gen (σ := σ) H hK hB₁ (R₀ := R + 1) (by linarith)
  obtain ⟨b₂, c₂, hb₂, hc₂, h₂⟩ := exists_torus_coef_gen (σ := σ) H hK hB₂ (R₀ := R + 1) (by linarith)
  let Yn : ∀ n : ℕ, TorusSite (n + 4) → Fin M.dim → ℝ := fun n => restr (n + 4) Y
  have hYn : ∀ n x a, |Yn n x a| ≤ R + 1 := fun n x a => (hR _).trans (by linarith)
  have hlim : ∀ y, ∀ᶠ n in Filter.atTop, yFld (Yn n) y = Y y := fun y =>
    (yFld_restr Y y.1).mono fun n hn => hn y.2
  have t₁ := kFam_tendsto_gen H.τ_pos hK hC₁ hV₁ k (Yn := fun n => yFld (Yn n)) (fun n y => hYn n _ _) hlim
  have t₂ := kFam_tendsto_gen H.τ_pos hK hC₂ hV₂ k (Yn := fun n => yFld (Yn n)) (fun n y => hYn n _ _) hlim
  have hexp : ∀ c : ℝ, 0 < c → ∀ b : ℝ,
      Filter.Tendsto (fun n : ℕ => b * Real.exp (-c * ((n + 4 : ℕ) : ℝ))) Filter.atTop (nhds 0) := fun c hc b => by
    have h5 : Filter.Tendsto (fun n : ℕ => Real.exp (-c * ((n + 4 : ℕ) : ℝ))) Filter.atTop (nhds 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have h6 : Filter.Tendsto (fun n : ℕ => ((n + 4 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 4)
      exact h6.const_mul_atTop_of_neg (by linarith)
    simpa using h5.const_mul b
  have h4 := (hexp c₁ hc₁ b₁).add (hexp c₂ hc₂ b₂)
  rw [add_zero] at h4
  have hsame : ∀ n, expCoef ((fullModel T fam spec h l).law (n + 4)) (vCo (L := L) V₁ (Yn n)) (wCo (L := L) V₁ (Yn n)) k =
      expCoef ((fullModel T fam spec h l).law (n + 4)) (vCo (L := L) V₂ (Yn n)) (wCo (L := L) V₂ (Yn n)) k := fun n => by
    have hb : ∀ (Z : EuclideanSpace ℝ (TorusSite ((n + 4) * L) × Fin M.dim)) (O : LatticeSite),
        ∃ R : ℝ, ∀ x, |shFld L O (zFld (L := L) (Yn n) Z) x| ≤ R := fun Z O =>
      ⟨_, fun x => zFld_le (by linarith : (0 : ℝ) ≤ R + 1) (hYn n) Z O x⟩
    have e1 : vCo (L := L) (m := n + 4) V₁ (Yn n) = vCo (L := L) V₂ (Yn n) := by
      funext j Z
      have := heq j _ (hb Z 0)
      rw [shFld_zero] at this
      exact this
    have e2 : wCo (L := L) (m := n + 4) V₁ (Yn n) = wCo (L := L) V₂ (Yn n) := by
      funext j Z
      exact Finset.sum_congr rfl fun O _ => heq j _ (hb Z (cen O))
    rw [e1, e2]
  have h5 : ∀ n : ℕ, ‖((kFam L C₁ V₁ k).ev (yFld (Yn n))).1 - ((kFam L C₂ V₂ k).ev (yFld (Yn n))).1‖ ≤
      b₁ * Real.exp (-c₁ * ((n + 4 : ℕ) : ℝ)) + b₂ * Real.exp (-c₂ * ((n + 4 : ℕ) : ℝ)) := fun n => by
    have e1 := h₁ h C₁ hC₁ hC₁h V₁ hV₁ l (n + 4) (Yn n) (hYn n) k
    have e2 := h₂ h C₂ hC₂ hC₂h V₂ hV₂ l (n + 4) (Yn n) (hYn n) k
    rw [hsame n, abs_sub_comm] at e1
    rw [Real.norm_eq_abs]
    exact (abs_sub_le _ _ _).trans (add_le_add e1 e2)
  have h6 := le_of_tendsto_of_tendsto (t₁.sub t₂).norm h4 (Filter.Eventually.of_forall h5)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h6)

/-! ### 3. The canonical coefficient -/

/-- One number that bounds all seven lists. -/
noncomputable def lBound (l : CanonLists M σ) : ℝ :=
  weightedL1Norm l.P4 + weightedL1Norm l.I2 + weightedL1Norm l.P5 + weightedL1Norm l.I3 + weightedL1Norm l.P6 +
    weightedL1Norm l.I4 + weightedL1Norm l.J2

lemma colorTerm_nonneg {n : ℕ} (c : ColorList M n σ) (p : (Fin n → Fin M.dim) × (Fin n → LatticeSite)) :
    0 ≤ |c.coeff p| * pathWeight σ (pathParam p.2) :=
  mul_nonneg (abs_nonneg _) (pathWeight_pathParam_pos σ p.2).le

lemma colorNorm_nonneg {n : ℕ} (c : ColorList M n σ) : 0 ≤ weightedL1Norm c := by
  unfold weightedL1Norm
  exact tsum_nonneg fun p => colorTerm_nonneg c p

lemma colorNorm_sum_le {n : ℕ} (c : ColorList M n σ) (S : Finset ((Fin n → Fin M.dim) × (Fin n → LatticeSite))) :
    ∑ p ∈ S, |c.coeff p| * pathWeight σ (pathParam p.2) ≤ weightedL1Norm c :=
  c.summable.sum_le_tsum S fun p _ => colorTerm_nonneg c p

lemma quadNorm_nonneg (c : FullQuadCoeffSpace σ) : 0 ≤ weightedL1Norm c :=
  weightedL1Norm_nonneg (fun p => (quadPacketWeight_pos σ p).le) c

/-- A pair of equal lists. -/
lemma pairCap_diag (A : ℝ) (l : CanonLists M σ) {b : ℝ} (hb : lBound l ≤ b) : PairCap A b l l := by
  have h1 := colorNorm_nonneg l.P4
  have h2 := quadNorm_nonneg l.I2
  have h3 := colorNorm_nonneg l.P5
  have h4 := colorNorm_nonneg l.I3
  have h5 := colorNorm_nonneg l.P6
  have h6 := colorNorm_nonneg l.I4
  have h7 := quadNorm_nonneg l.J2
  unfold lBound at hb
  have hc : ∀ {n : ℕ} (c : ColorList M n σ) (S : Finset ((Fin n → Fin M.dim) × (Fin n → LatticeSite))),
      ∑ p ∈ S, pairNorm A (c.coeff p, c.coeff p) * pathWeight σ (pathParam p.2) ≤ weightedL1Norm c := fun c S => by
    simp only [pairNorm_diag]
    exact colorNorm_sum_le c S
  have hq : ∀ (c : FullQuadCoeffSpace σ) (S : Finset (LatticeSite × LatticeSite)),
      ∑ p ∈ S, pairNorm A (c.coeff p, c.coeff p) * quadPacketWeight σ p ≤ weightedL1Norm c := fun c S => by
    simp only [pairNorm_diag]
    exact wl1_sum_le (fun p => (quadPacketWeight_pos σ p).le) c S
  exact ⟨fun S => (hc _ S).trans (by linarith), fun S => (hq _ S).trans (by linarith),
    fun S => (hc _ S).trans (by linarith), fun S => (hc _ S).trans (by linarith), fun S => (hc _ S).trans (by linarith),
    fun S => (hc _ S).trans (by linarith), fun S => (hq _ S).trans (by linarith)⟩

/-- One depth with its lists, as a pair. -/
noncomputable def DI.diag (L : ℕ) (h : ℕ) (l : CanonLists M σ) : DI M L σ (lBound l) where
  h := h
  A := 0
  hA := le_rfl
  hist := by norm_num
  l := l
  l' := l
  cap := pairCap_diag 0 l le_rfl

open Classical in
/-- Families that represent the vertex at depth `h`. -/
noncomputable def chV (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (spec : GroupObsSpec M L) (τ : ℝ) (h : ℕ)
    (l : CanonLists M σ) : Fin 4 → Fam (Leg M.dim) :=
  if hex : ∃ V : Fin 4 → Fam (Leg M.dim), ∃ B r : ℝ, 0 ≤ B ∧ 0 < r ∧ r ≤ 1 ∧
      VertexOrders M T fam spec (DI.diag L h l) τ B r V then hex.choose else fun _ => Fam.zero

lemma chV_spec (H : StepCtx M T L fam spec τ) (hσ : 7 * τ ≤ σ * L) (h : ℕ) (l : CanonLists M σ) :
    ∃ B r : ℝ, 0 ≤ B ∧ 0 < r ∧ r ≤ 1 ∧ VertexOrders M T fam spec (DI.diag L h l) τ B r (chV T fam spec τ h l) := by
  obtain ⟨B, r, hB, hr, hr1, hV⟩ := exists_vertexOrders (β := lBound l) H hσ
  have hex : ∃ V : Fin 4 → Fam (Leg M.dim), ∃ B r : ℝ, 0 ≤ B ∧ 0 < r ∧ r ≤ 1 ∧
      VertexOrders M T fam spec (DI.diag L h l) τ B r V := by
    obtain ⟨V, hV⟩ := hV (DI.diag L h l); exact ⟨V, B, r, hB, hr, hr1, hV⟩
  unfold chV
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-- **The coefficient of `g ^ k`** at depth `h` with the lists `l`. -/
noncomputable def Pk (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (spec : GroupObsSpec M L) (τ : ℝ) (h : ℕ)
    (l : CanonLists M σ) (k : ℕ) (Y : CLeg M.dim → ℝ) : ℝ :=
  ((kFam L (planeCov fam h) (chV T fam spec τ h l) k).ev Y).1

lemma aFun_ev_snd {s : DI M L σ β} {B r : ℝ} {V : Fin 4 → Fam (Leg M.dim)}
    (hr : 0 < r) (hτ : 0 ≤ τ) (hV : VertexOrders M T fam spec s τ B r V) {β' : ℝ} {s' : DI M L σ β'} {B' r' : ℝ}
    {V' : Fin 4 → Fam (Leg M.dim)} (hr' : 0 < r') (hV' : VertexOrders M T fam spec s' τ B' r' V')
    (hs : s'.h = s.h + 1) (hs' : s'.l = s.l') {ζ : Leg M.dim → ℝ} (hζ : ∃ R : ℝ, ∀ x, |ζ x| ≤ R) (j : Fin 4) :
    ((V j).ev ζ).2 = ((V' j).ev ζ).1 := by
  obtain ⟨R, hR⟩ := hζ
  set S : ℝ := |R| + 1 with hS
  have hS1 : 1 ≤ S := by rw [hS]; linarith [abs_nonneg R]
  have hS0 : 0 < S := by linarith
  have hb : ∀ x, |ζ x| ≤ S := fun x => (hR x).trans (by linarith [le_abs_self R])
  have hw : ∀ x, 1 ≤ lwt (d := M.dim) L τ 0 x := fun x => one_le_lwt L hτ 0 x
  set t₀ : ℝ := min 1 (min (r / S) (r' / S)) with ht₀
  have ht₀0 : 0 < t₀ := lt_min one_pos (lt_min (div_pos hr hS0) (div_pos hr' hS0))
  have hsz : ∀ {q : ℝ} {t : ℝ}, 0 < q → 0 < t → t ≤ q / S → ∀ x, |t * ζ x| ≤ q := fun {q t} hq ht htq x => by
    rw [abs_mul, abs_of_pos ht]
    calc t * |ζ x| ≤ q / S * S := mul_le_mul htq (hb x) (abs_nonneg _) (by positivity)
      _ = q := div_mul_cancel₀ _ hS0.ne'
  set c : ℕ → ℝ := fun i => if hi : 1 ≤ i ∧ i ≤ 4 then
    ((V ⟨i - 1, by omega⟩).ev ζ).2 - ((V' ⟨i - 1, by omega⟩).ev ζ).1 else 0 with hc
  have h2 := coeffs_zero_of_order (J := 4) (k := 5) c ht₀0 (C := (B + B') * S ^ 7) fun t ht htt => by
    have ht1 : t ≤ 1 := htt.trans (min_le_left _ _)
    have e1 := hV.exp ζ t S ht ht1 hS1 (hsz hr ht (htt.trans ((min_le_right _ _).trans (min_le_left _ _))))
      (fun x => (hb x).trans (le_mul_of_one_le_right hS0.le (hw x))) ⟨S, hb⟩
    have e2 := hV'.exp ζ t S ht ht1 hS1 (hsz hr' ht (htt.trans ((min_le_right _ _).trans (min_le_right _ _))))
      (fun x => (hb x).trans (le_mul_of_one_le_right hS0.le (hw x))) ⟨S, hb⟩
    have e1' : |aFun M T fam spec (s.h + 1) s.l' t ζ - ∑ j : Fin 4, t ^ ((j : ℕ) + 1) * ((V j).ev ζ).2| ≤
        B * (t ^ 5 * S ^ 7) := by
      refine le_trans (le_trans (le_of_eq ?_) (norm_snd_le _)) e1
      rw [Real.norm_eq_abs, Prod.snd_sub, Prod.snd_sum]; rfl
    have e2' : |aFun M T fam spec (s.h + 1) s.l' t ζ - ∑ j : Fin 4, t ^ ((j : ℕ) + 1) * ((V' j).ev ζ).1| ≤
        B' * (t ^ 5 * S ^ 7) := by
      rw [← hs, ← hs']
      refine le_trans (le_trans (le_of_eq ?_) (norm_fst_le _)) e2
      rw [Real.norm_eq_abs, Prod.fst_sub, Prod.fst_sum]; rfl
    have e3 : ∑ i ∈ Finset.range (4 + 1), t ^ i * c i =
        (aFun M T fam spec (s.h + 1) s.l' t ζ - ∑ j : Fin 4, t ^ ((j : ℕ) + 1) * ((V' j).ev ζ).1) -
          (aFun M T fam spec (s.h + 1) s.l' t ζ - ∑ j : Fin 4, t ^ ((j : ℕ) + 1) * ((V j).ev ζ).2) := by
      rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib, Finset.sum_range_succ', Finset.sum_range]
      have : c 0 = 0 := by simp [hc]
      rw [this, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : c ((j : ℕ) + 1) = ((V j).ev ζ).2 - ((V' j).ev ζ).1 := by
        simp only [hc]
        rw [dite_eq_left (show 1 ≤ (j : ℕ) + 1 ∧ (j : ℕ) + 1 ≤ 4 from ⟨by omega, by omega⟩)]
        rfl
      rw [this]; ring
    rw [e3]
    refine (abs_sub _ _).trans ((add_le_add e2' e1').trans (le_of_eq (by ring)))
  have h3 := h2 ((j : ℕ) + 1) (by omega) (by omega)
  simp only [hc] at h3
  rw [dite_eq_left (show 1 ≤ (j : ℕ) + 1 ∧ (j : ℕ) + 1 ≤ 4 from ⟨by omega, by omega⟩)] at h3
  exact sub_eq_zero.mp h3

end Model

end PCMMassGap
