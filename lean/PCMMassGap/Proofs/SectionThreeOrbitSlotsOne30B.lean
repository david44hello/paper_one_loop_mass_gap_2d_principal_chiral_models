-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitPk30B
import Mathlib

/-!
# Section 3, the canonical orbit: the contribution of one vertex

In the coefficient of `g ^ (j + 1)` the vertex coefficient `V j` occurs only alone, with all its fluctuations contracted. For a
homogeneous family the part of top degree in the coarse field is its value without fluctuation.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

/-! ### 1. One vertex -/

section One

variable {d : ℕ}

/-- A vertex with its fluctuations contracted. -/
noncomputable def slt_one (L : ℕ) (C : FLeg d → FLeg d → RPair) (F : Fam (Leg d)) : Fam (CLeg d) :=
  ⟨F.ι, fun i => F.a i * conn C (fLists L (fun _ : Fin 1 => F.m i) Fin.elim0), fun i => cPart (F.m i)⟩

lemma slt_shC_zero (l : List (CLeg d)) : l.map (shC 0) = l := by
  have : (shC 0 : CLeg d → CLeg d) = id := funext fun y => by unfold shC; rw [latAdd_zero_oc]; rfl
  rw [this, List.map_id]

lemma slt_cList_one (l : List (Leg d)) (O : Fin 0 → LatticeSite) : cList (fun _ : Fin 1 => l) O = cPart l := by
  unfold cList
  rw [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil]
  exact slt_shC_zero _

/-- The index of the contraction of one vertex. -/
def slt_oneE (F : Fam (Leg d)) : F.ι ≃ (∀ _ : Fin 1, F.ι) × (Fin 0 → LatticeSite) where
  toFun i := (fun _ => i, Fin.elim0)
  invFun p := p.1 0
  left_inv _ := rfl
  right_inv p := by
    refine Prod.ext (funext fun t => ?_) (funext fun t => t.elim0)
    rw [Fin.fin_one_eq_zero t]

lemma slt_one_a (L : ℕ) (C : FLeg d → FLeg d → RPair) (F : Fam (Leg d)) (i : F.ι) :
    (connFam L C fun _ : Fin 1 => F).a (slt_oneE F i) = (slt_one L C F).a i := by
  change (∏ _t : Fin 1, F.a i) * conn C _ = F.a i * conn C _
  rw [Fin.prod_univ_one]; rfl

lemma slt_one_m (L : ℕ) (C : FLeg d → FLeg d → RPair) (F : Fam (Leg d)) (i : F.ι) :
    (connFam L C fun _ : Fin 1 => F).m (slt_oneE F i) = (slt_one L C F).m i := slt_cList_one _ _

lemma slt_one_ev (L : ℕ) (C : FLeg d → FLeg d → RPair) (F : Fam (Leg d)) (Y : CLeg d → ℝ) :
    (connFam L C fun _ : Fin 1 => F).ev Y = (slt_one L C F).ev Y := by
  unfold Fam.ev
  refine ((slt_oneE F).tsum_eq fun p => (connFam L C fun _ : Fin 1 => F).term Y p).symm.trans (tsum_congr fun i => ?_)
  unfold Fam.term
  rw [slt_one_a, slt_one_m]

lemma slt_one_normLe {L : ℕ} {C : FLeg d → FLeg d → RPair} {F : Fam (Leg d)} {A B : ℝ} {w : CLeg d → ℝ}
    (h : (connFam L C fun _ : Fin 1 => F).NormLe A w B) : (slt_one L C F).NormLe A w B := fun S => by
  have h1 := h (Finset.map (slt_oneE F).toEmbedding S)
  have h2 := Finset.sum_map (κ := (connFam L C fun _ : Fin 1 => F).ι) S (slt_oneE F).toEmbedding fun p =>
    pairNorm A ((connFam L C fun _ : Fin 1 => F).a p) * mprod w ((connFam L C fun _ : Fin 1 => F).m p)
  refine le_trans (le_of_eq ?_) h1
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h2.symm
  exact (congrArg₂ (fun a m => pairNorm A a * mprod w m) (slt_one_a L C F i) (slt_one_m L C F i)).symm

/-- One vertex without fine letters. -/
lemma slt_conn_nil (C : FLeg d → FLeg d → RPair) {l : Fin 1 → List (FLeg d)} (h : ∀ t, l t = []) : conn C l = 1 := by
  have h1 : labsN l (Finset.univ : Finset (Fin 0)) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
    rcases mem_labsN.mp hp with ⟨-, h2⟩ | ⟨t, -⟩
    · rw [h] at h2; exact absurd h2 (Nat.not_lt_zero _)
    · exact t.elim0
  have h2 : labsD l (Finset.univ : Finset (Fin 0)) = ∅ := by
    have : (Finset.univ : Finset (Fin 0)) = ∅ := rfl
    rw [this, labsD_empty]
  unfold conn
  rw [ursell_eq, h1, wick_empty]
  simp [Finset.ssubsets]

lemma slt_parts_nil {l : List (Leg d)} (h : (cPart l).length = l.length) : fPart l = [] := by
  have := length_cPart_add_fPart l
  exact List.length_eq_zero_iff.mp (by omega)

/-- **Top degree.** For a homogeneous family the part of top degree is the value without fluctuation. -/
lemma slt_one_top (L : ℕ) (C : FLeg d → FLeg d → RPair) {F : Fam (Leg d)} {n : ℕ} (hn : F.Homog n) (Y : CLeg d → ℝ) :
    ((slt_one L C F).degF n).ev Y = F.ev (Sum.elim Y fun _ => 0) := by
  classical
  unfold Fam.ev
  let f : F.ι → RPair := fun i => (slt_one L C F).term Y i
  have h1 := tsum_subtype {i : F.ι | (cPart (F.m i)).length = n} f
  refine h1.trans (tsum_congr fun i => ?_)
  rw [Set.indicator_apply]
  simp only [f]
  unfold Fam.term
  rw [mprod_eq_parts (Sum.elim Y fun _ => 0)]
  by_cases hi : (cPart (F.m i)).length = n
  · rw [ite_eq_left (show i ∈ {i : F.ι | (cPart (F.m i)).length = n} from hi)]
    have h2 : fPart (F.m i) = [] := slt_parts_nil (hi.trans (hn i).symm)
    change mprod Y (cPart (F.m i)) • (F.a i * conn C _) = _
    rw [slt_conn_nil C fun t => by unfold fLists; rw [h2]; rfl, h2, mprod_nil, mul_one, mul_one]
    rfl
  · rw [ite_eq_right (show i ∉ {i : F.ι | (cPart (F.m i)).length = n} from hi)]
    have h2 : fPart (F.m i) ≠ [] := fun h => hi (by
      have := length_cPart_add_fPart (F.m i)
      rw [h, List.length_nil, add_zero, hn i] at this; exact this)
    obtain ⟨x, l, hl⟩ := List.exists_cons_of_ne_nil h2
    rw [hl, mprod_cons]
    simp

/-- Above the degree of the family there is nothing. -/
lemma slt_one_above (L : ℕ) (C : FLeg d → FLeg d → RPair) {F : Fam (Leg d)} {n m : ℕ} (hn : F.Homog n) (hm : n < m)
    (Y : CLeg d → ℝ) : ((slt_one L C F).degF m).ev Y = 0 := by
  have h1 : IsEmpty ((slt_one L C F).degF m).ι := ⟨fun i => by
    have h2 : (cPart (F.m i.1)).length = m := i.2
    have h3 := length_cPart_add_fPart (F.m i.1)
    rw [hn i.1] at h3
    omega⟩
  unfold Fam.ev
  exact tsum_empty

/-- A sum over an index set with a bounded degree. -/
lemma slt_tsum_deg {ι : Type} (len : ι → ℕ) (N : ℕ) (hN : ∀ i, len i ≤ N) {f : ι → RPair} (hf : Summable f) :
    ∑' i, f i = ∑ n ∈ Finset.range (N + 1), ∑' i : {i // len i = n}, f i := by
  classical
  have h1 : ∀ n, Summable fun i => if len i = n then f i else 0 := fun n => by
    refine Summable.of_norm_bounded hf.norm fun i => ?_
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  have h2 : ∀ n, ∑' i : {i // len i = n}, f i = ∑' i, if len i = n then f i else 0 := fun n => by
    refine (tsum_subtype {i : ι | len i = n} f).trans (tsum_congr fun i => ?_)
    rw [Set.indicator_apply]; rfl
  simp only [h2]
  rw [← Summable.tsum_finsetSum fun n _ => h1 n]
  refine tsum_congr fun i => ?_
  rw [Finset.sum_ite_eq (Finset.range (N + 1)) (len i), ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le (hN i)))]

/-- Decomposition of the vertex into homogeneous parts. -/
lemma slt_one_sum (L : ℕ) (C : FLeg d → FLeg d → RPair) {F : Fam (Leg d)} {N : ℕ} (hN : ∀ i, (F.m i).length ≤ N)
    {Y : CLeg d → ℝ} (hs : Summable ((slt_one L C F).term Y)) :
    (slt_one L C F).ev Y = ∑ n ∈ Finset.range (N + 1), (slt_one L C (F.degF n)).ev Y :=
  slt_tsum_deg (fun i => (F.m i).length) N hN hs

end One

/-! ### 2. The coefficient of the logarithm -/

section Pick

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ : ℝ}

lemma slt_connFam_summable (hτ : 0 < τ) {K B : ℝ} (hK : 1 ≤ K) {C : FLeg M.dim → FLeg M.dim → RPair}
    (hC : ∀ x y, pairNorm 0 (C x y) ≤ K * Real.exp (-(τ / 2) * (latDist x.1 y.1 / L))) {V : Fin 4 → Fam (Leg M.dim)}
    (hV : VBound L 0 τ B V) {n : ℕ} (js : Fin (n + 1) → Fin 4) {Y : CLeg M.dim → ℝ} (hY : ∃ R : ℝ, ∀ y, |Y y| ≤ R) :
    Summable ((connFam L C fun t => V (js t)).term Y) := by
  obtain ⟨R, hR⟩ := hY
  exact connFam_term_summable C hC (fun t => V (js t)) (fun t => hV.norm (js t))
    (fun t i => (by have := (hV.len (js t) i).1; omega : ((V (js t)).m i).length ≤ 6)) (by linarith) hK (by positivity) Y
    (R := |R| + 1) (by linarith [abs_nonneg R]) fun y => (hR y).trans (by linarith [le_abs_self R])

/-- **Two sets of vertices that agree below `j`** give coefficients of `g ^ (j + 1)` that differ by the vertex `j` alone. -/
theorem slt_pick (hτ : 0 < τ) {K B B' : ℝ} (hK : 1 ≤ K) {C : FLeg M.dim → FLeg M.dim → RPair}
    (hC : ∀ x y, pairNorm 0 (C x y) ≤ K * Real.exp (-(τ / 2) * (latDist x.1 y.1 / L))) {V V' : Fin 4 → Fam (Leg M.dim)}
    (hV : VBound L 0 τ B V) (hV' : VBound L 0 τ B' V') {j : Fin 4} (hj : ∀ i < j, V i = V' i) {Y : CLeg M.dim → ℝ}
    (hY : ∃ R : ℝ, ∀ y, |Y y| ≤ R) :
    ((kFam L C V (j + 1)).ev Y).1 - ((kFam L C V' (j + 1)).ev Y).1 =
      ((slt_one L C (V j)).ev Y).1 - ((slt_one L C (V' j)).ev Y).1 := by
  classical
  rw [kFam_ev_fst (fun p => slt_connFam_summable hτ hK hC hV p.2 hY), kFam_ev_fst (fun p => slt_connFam_summable hτ hK hC hV' p.2 hY),
    ← Finset.sum_sub_distrib]
  let p₀ : PickIdx := ⟨0, fun _ => j⟩
  rw [Finset.sum_eq_single p₀]
  · have h1 : pickOrd p₀.2 = (j : ℕ) + 1 := by
      change ∑ _t : Fin 1, ((j : ℕ) + 1) = _
      rw [Fin.sum_univ_one]
    have h2 : pickWt p₀.1 = 1 := by change pickWt 0 = 1; unfold pickWt; norm_num
    rw [ite_eq_left h1, ite_eq_left h1, h2, one_mul, one_mul, ← slt_one_ev, ← slt_one_ev]
    rfl
  · rintro ⟨n, js⟩ - hne
    by_cases ho : pickOrd js = (j : ℕ) + 1
    · rw [ite_eq_left ho, ite_eq_left ho]
      have h3 : ∀ t, js t < j := fun t => by
        have hsum : ∑ t, ((js t : ℕ) + 1) = (j : ℕ) + 1 := ho
        by_cases hn : (n : ℕ) = 0
        · exfalso
          apply hne
          obtain ⟨n, hn4⟩ := n
          simp only at hn
          subst hn
          have h4 : js = fun _ => j := by
            funext t
            rw [Fin.fin_one_eq_zero t]
            have h5 : ∑ t : Fin 1, ((js t : ℕ) + 1) = (j : ℕ) + 1 := hsum
            rw [Fin.sum_univ_one] at h5
            exact Fin.ext (by omega)
          rw [h4]; rfl
        · have hcard : 1 < Fintype.card (Fin ((n : ℕ) + 1)) := by rw [Fintype.card_fin]; omega
          obtain ⟨s, hs⟩ := Fintype.exists_ne_of_one_lt_card hcard t
          have h4 := Finset.add_le_sum (f := fun t => (js t : ℕ) + 1) (s := Finset.univ) (fun i _ => Nat.zero_le _)
            (Finset.mem_univ t) (Finset.mem_univ s) hs.symm
          rw [hsum] at h4
          exact Fin.lt_def.mpr (by omega)
      have h5 : (fun t => V (js t)) = fun t => V' (js t) := funext fun t => hj _ (h3 t)
      change pickWt n * ((connFam L C fun t => V (js t)).ev Y).1 - pickWt n * ((connFam L C fun t => V' (js t)).ev Y).1 = 0
      rw [h5, sub_self]
    · rw [ite_eq_right ho, ite_eq_right ho, sub_self]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Families with the vertex `F` at the place `j` and nothing else. -/
noncomputable def slt_put {d : ℕ} (j : Fin 4) (F : Fam (Leg d)) (i : Fin 4) : Fam (Leg d) := if i = j then F else Fam.zero

omit [NeZero L] in
lemma slt_put_bd {d : ℕ} {B : ℝ} {j : Fin 4} {F : Fam (Leg d)} (hF : F.NormLe 0 (lwt L τ 0) B)
    (hl : ∀ i, (F.m i).length ≤ j + 3 ∧ (F.m i).length % 2 = (j + 1) % 2) : VBound L 0 τ B (slt_put j F) := by
  refine ⟨le_rfl, fun i => ?_, fun i => ?_⟩
  · unfold slt_put; split_ifs
    · exact hF
    · exact Fam.zero_normLe hF.nonneg
  · by_cases hi : i = j
    · subst hi
      have : slt_put i F i = F := ite_eq_left rfl
      rw [this]; exact hl
    · have : slt_put j F i = Fam.zero := ite_eq_right hi
      rw [this]; intro e; exact e.elim

/-- **A contracted vertex depends only on the values of the vertex.** -/
theorem slt_one_congr (H : TorCtx M T L fam spec τ) (l : CanonLists M σ) (h : ℕ) {B B' : ℝ} {j : Fin 4} {F F' : Fam (Leg M.dim)}
    (hF : F.NormLe 0 (lwt L τ 0) B) (hF' : F'.NormLe 0 (lwt L τ 0) B')
    (hl : ∀ i, (F.m i).length ≤ j + 3 ∧ (F.m i).length % 2 = (j + 1) % 2)
    (hl' : ∀ i, (F'.m i).length ≤ j + 3 ∧ (F'.m i).length % 2 = (j + 1) % 2)
    (heq : ∀ ζ : Leg M.dim → ℝ, (∃ R : ℝ, ∀ x, |ζ x| ≤ R) → (F.ev ζ).1 = (F'.ev ζ).1) {Y : CLeg M.dim → ℝ}
    (hY : ∃ R : ℝ, ∀ y, |Y y| ≤ R) :
    ((slt_one L (planeCov fam h) F).ev Y).1 = ((slt_one L (planeCov fam h) F').ev Y).1 := by
  obtain ⟨K, hK, hC⟩ := planeCov_le H.toStepCtx
  have hC0 := hC h 0 le_rfl (by norm_num)
  have h1 := kFam_unique H l hK h hC0 hC0 (planeCov_fst h) (planeCov_fst h) hF.nonneg hF'.nonneg (slt_put_bd hF hl)
    (slt_put_bd hF' hl') (fun i ζ hζ => by
      unfold slt_put; split_ifs
      · exact heq ζ hζ
      · rfl) ((j : ℕ) + 1) hY
  have h2 := slt_pick (V := slt_put j F) (V' := slt_put j F') H.τ_pos hK hC0 (slt_put_bd hF hl) (slt_put_bd hF' hl') (j := j)
    (fun i hi => by unfold slt_put; rw [ite_eq_right hi.ne, ite_eq_right hi.ne]) hY
  have e1 : slt_put j F j = F := ite_eq_left rfl
  have e2 : slt_put j F' j = F' := ite_eq_left rfl
  rw [h1, sub_self, e1, e2] at h2
  exact (sub_eq_zero.mp h2.symm)

/-- Norm of a contracted vertex. -/
lemma slt_one_norm (H : StepCtx M T L fam spec τ) (h : ℕ) {B : ℝ} {j : Fin 4} {F : Fam (Leg M.dim)}
    (hF : F.NormLe 0 (lwt L τ 0) B) (hl : ∀ i, (F.m i).length ≤ j + 3) :
    ∃ B' : ℝ, (slt_one L (planeCov fam h) F).NormLe 0 (cwt 0) B' := by
  obtain ⟨K, hK, hC⟩ := planeCov_le H
  have hτ := H.τ_pos
  obtain ⟨B', _, h1⟩ := connFam_normLe 0 6 (β := B) (ε := τ / 2) (σ := 0) (τ := τ) hK (by positivity) le_rfl (by linarith) hτ.le
    (by rw [mul_zero]; positivity)
  exact ⟨B', slt_one_normLe (h1 le_rfl (planeCov fam h) (hC h 0 le_rfl (by norm_num)) (fun _ => F) (fun _ => hF)
    fun _ i => (by have := hl i; omega))⟩

end Pick

end PCMMassGap
