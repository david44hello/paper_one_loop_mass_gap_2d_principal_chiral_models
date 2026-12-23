-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasDefs30B
public import PCMMassGap.Proofs.SectionThreeVacuumLaw30B
import Mathlib

/-!
# Section 3, the gas of one step: counting on the torus

Tools for the sums of the envelopes, without the data of a step.

* `hit_block_dist`: the map to the blocks divides distances by `L`.
* `hit_sum_fine`, `hit_site_sum`: sums over fine sites and sums of exponential weights over sites.
* `hit_subset_sum`: the sum over all sets of sites is a product over the sites.
* `hit_net`, `hit_record_cover`: a record of load `s` is covered by few balls of radius of order `L R`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

/-! ### 1. Blocks -/

section Blocks

variable {m L : ℕ} [NeZero m] [NeZero L]

lemma hit_zmod_block_val (a b : ZMod (m * L)) :
    (((b.val / L : ℕ) : ZMod m) - ((a.val / L : ℕ) : ZMod m)).val ≤ (b - a).val / L + 1 := by
  have hLpos : 0 < L := NeZero.pos L
  set d := (b - a).val with hd
  have hb : b.val = (a.val + d) % (m * L) := by
    rw [hd, ← ZMod.val_add]; congr 1; ring
  have h1 : ((b.val / L : ℕ) : ZMod m) = (((a.val + d) / L : ℕ) : ZMod m) := by
    rw [hb, Nat.mod_mul_left_div_self, ZMod.natCast_mod]
  have h2 : a.val / L ≤ (a.val + d) / L := Nat.div_le_div_right (Nat.le_add_right _ _)
  rw [h1, ← Nat.cast_sub h2, ZMod.val_natCast]
  refine (Nat.mod_le _ _).trans ?_
  have h3 : (a.val + d) / L ≤ a.val / L + d / L + 1 := by
    have e1 := Nat.div_add_mod a.val L
    have e2 := Nat.div_add_mod d L
    have e3 := Nat.mod_lt a.val hLpos
    have e4 := Nat.mod_lt d hLpos
    refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hLpos).2 ?_)
    nlinarith
  omega

/-- The map to the blocks divides distances by `L`. -/
lemma hit_block_dist (x y : TorusSite (m * L)) :
    torusSiteDist m (blockOfFine m L x) (blockOfFine m L y) ≤ torusSiteDist (m * L) x y / L + 2 := by
  have h : ∀ a b : ZMod (m * L), zmodDist m ((a.val / L : ℕ) : ZMod m) ((b.val / L : ℕ) : ZMod m) ≤
      zmodDist (m * L) a b / L + 1 := by
    intro a b
    unfold zmodDist
    rcases min_cases (a - b).val (b - a).val with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [h1]; exact (min_le_left _ _).trans (hit_zmod_block_val b a)
    · rw [h1]; exact (min_le_right _ _).trans (hit_zmod_block_val a b)
  have h1 := h x.1 y.1
  have h2 := h x.2 y.2
  have h3 : zmodDist (m * L) x.1 y.1 / L + zmodDist (m * L) x.2 y.2 / L ≤
      (zmodDist (m * L) x.1 y.1 + zmodDist (m * L) x.2 y.2) / L := Nat.div_add_div_le_add_div
  unfold torusSiteDist
  change zmodDist m _ _ + zmodDist m _ _ ≤ _
  simp only [blockOfFine]
  omega

/-- A block has at most `L²` sites. -/
lemma hit_block_card (Y : TorusSite m) :
    (Finset.univ.filter fun x : TorusSite (m * L) => blockOfFine m L x = Y).card ≤ L ^ 2 := by
  have hsub : (Finset.univ.filter fun x : TorusSite (m * L) => blockOfFine m L x = Y) ⊆
      (Finset.univ : Finset (Fin L × Fin L)).image (vac_pt m L Y) := by
    intro x hx
    obtain ⟨p, hp⟩ := vac_exists_pt x
    rw [(Finset.mem_filter.1 hx).2] at hp
    exact Finset.mem_image.2 ⟨p, Finset.mem_univ _, hp.symm⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  simp [sq]

/-- A sum over the fine sites of a function of the block. -/
lemma hit_sum_fine {F : TorusSite m → ℝ} (hF : ∀ Y, 0 ≤ F Y) :
    ∑ x : TorusSite (m * L), F (blockOfFine m L x) ≤ (L : ℝ) ^ 2 * ∑ Y, F Y := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun x : TorusSite (m * L) => blockOfFine m L x) (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
  refine Finset.sum_le_sum fun Y _ => ?_
  rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2], Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hit_block_card Y) (hF Y)

end Blocks

/-! ### 2. Sums of exponential weights -/

/-- Weight of a site `X` seen from `Y`, on the scale `r`. -/
noncomputable def hitW (m r : ℕ) (Y X : TorusSite m) : ℝ := Real.exp (-(2 * ((torusSiteDist m Y X / r : ℕ) : ℝ)))

lemma hit_W_pos (m r : ℕ) (Y X : TorusSite m) : 0 < hitW m r Y X := Real.exp_pos _

/-- A site at scaled distance at most `k` pays for the weight with `exp(2 k)`. -/
lemma hit_one_le_W {m r : ℕ} {Y X : TorusSite m} {k : ℝ} (h : ((torusSiteDist m Y X / r : ℕ) : ℝ) ≤ k) :
    1 ≤ Real.exp (2 * k) * hitW m r Y X := by
  unfold hitW
  rw [← Real.exp_add]
  exact Real.one_le_exp (by linarith)

lemma hit_shell_le (r k : ℕ) (hr : 1 ≤ r) :
    (((2 * (r * (k + 1)) + 1) ^ 2 : ℕ) : ℝ) * Real.exp (-(2 * (k : ℝ))) ≤
      36 * (r : ℝ) ^ 2 * Real.exp (-1) ^ k := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h1 : (k : ℝ) + 1 ≤ 2 * Real.exp ((k : ℝ) / 2) := by
    have := Real.add_one_le_exp ((k : ℝ) / 2)
    linarith
  have h2 : ((k : ℝ) + 1) ^ 2 ≤ 4 * Real.exp k := by
    calc ((k : ℝ) + 1) ^ 2 ≤ (2 * Real.exp ((k : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = 4 * Real.exp k := by
        rw [mul_pow, ← Real.exp_nat_mul]; norm_num; ring_nf
  have h3 : (2 * ((r : ℝ) * (k + 1)) + 1) ^ 2 ≤ 9 * (r : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2 := by
    have h4 : 1 ≤ (r : ℝ) * (k + 1) := by nlinarith
    nlinarith
  have h5 : Real.exp (-1) ^ k = Real.exp k * Real.exp (-(2 * (k : ℝ))) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
  push_cast
  rw [h5]
  calc (2 * ((r : ℝ) * (k + 1)) + 1) ^ 2 * Real.exp (-(2 * (k : ℝ)))
      ≤ 9 * (r : ℝ) ^ 2 * (4 * Real.exp k) * Real.exp (-(2 * (k : ℝ))) := by gcongr; exact h3.trans (by gcongr)
    _ = _ := by ring

/-- The weights have a sum of at most `100 r²`. -/
lemma hit_site_sum (m : ℕ) [NeZero m] {r : ℕ} (hr : 1 ≤ r) (Y : TorusSite m) :
    ∑ X, hitW m r Y X ≤ 100 * (r : ℝ) ^ 2 := by
  let κ : TorusSite m → ℕ := fun X => torusSiteDist m Y X / r
  have hmaps : ∀ X ∈ (Finset.univ : Finset (TorusSite m)), κ X ∈ (Finset.univ : Finset (TorusSite m)).image κ :=
    fun X hX => Finset.mem_image_of_mem κ hX
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ k ∈ (Finset.univ : Finset (TorusSite m)).image κ,
      ∑ X ∈ Finset.univ.filter (fun X => κ X = k), hitW m r Y X ≤ 36 * (r : ℝ) ^ 2 * Real.exp (-1) ^ k := by
    intro k _
    refine le_trans ?_ (hit_shell_le r k hr)
    rw [Finset.sum_congr rfl (g := fun _ => Real.exp (-(2 * (k : ℝ)))) fun X hX => by
      unfold hitW
      rw [show torusSiteDist m Y X / r = k from (Finset.mem_filter.1 hX).2]]
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hsub : Finset.univ.filter (fun X => κ X = k) ⊆
        Finset.univ.filter (fun X : TorusSite m => torusSiteDist m Y X ≤ r * (k + 1)) := by
      intro X hX
      have h1 : torusSiteDist m Y X / r = k := (Finset.mem_filter.1 hX).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      have h2 := Nat.lt_mul_div_succ (torusSiteDist m Y X) (show 0 < r by omega)
      rw [h1] at h2; exact h2.le
    exact_mod_cast (Finset.card_le_card hsub).trans (torusSiteDist_ball_card_le m Y (r * (k + 1)))
  refine (Finset.sum_le_sum hfib).trans ?_
  rw [← Finset.mul_sum]
  have he : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.exp_one_gt_d9])
  have hgeo : ∑ k ∈ (Finset.univ : Finset (TorusSite m)).image κ, Real.exp (-1) ^ k ≤ 2 := by
    have hs : Summable fun k : ℕ => Real.exp (-1) ^ k :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (by linarith)
    refine (hs.sum_le_tsum _ fun k _ => by positivity).trans ?_
    rw [tsum_geometric_of_lt_one (Real.exp_pos _).le (by linarith)]
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have : (0 : ℝ) ≤ (r : ℝ) ^ 2 := by positivity
  nlinarith

/-- The sum over all sets of sites of a product is at most an exponential of a sum. -/
lemma hit_subset_sum {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ J : Finset ι, ∏ i ∈ J, w i ≤ Real.exp (∑ i, w i) := by
  have h : ∑ J : Finset ι, ∏ i ∈ J, w i = ∏ i, (1 + w i) := by
    rw [Finset.prod_one_add, Finset.powerset_univ]
  rw [h, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => by linarith [hw i]) fun i _ => by
    linarith [Real.add_one_le_exp (w i)]

/-! ### 3. Coordinate paths -/

lemma hit_btw_dist {m : ℕ} {a b c : ZMod m} (h : btw m a c b) : zmodDist m a c ≤ zmodDist m a b := by
  unfold btw at h; omega

/-- A site on a coordinate path is no farther from the start than the end. -/
lemma hit_boxPath_dist {m : ℕ} [NeZero m] {a b c : TorusSite m} (h : c ∈ boxPath m a b) :
    torusSiteDist m a c ≤ torusSiteDist m a b := by
  unfold torusSiteDist
  rcases (Finset.mem_filter.1 h).2 with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · have := hit_btw_dist h1; rw [h2, zmodDist_self]; omega
  · have := hit_btw_dist h1; rw [h2]; omega
  · have := hit_btw_dist h1; rw [h2, zmodDist_self]; omega
  · have := hit_btw_dist h1; rw [h2]; omega

/-- A coordinate path, thickened by `r`, has few sites. -/
lemma hit_boxPath_card {m : ℕ} [NeZero m] (a b : TorusSite m) (r : ℕ) :
    (Finset.univ.filter fun Y => ∃ c ∈ boxPath m a b, torusSiteDist m c Y ≤ r).card ≤
      4 * ((2 * r + 1) * (2 * (torusSiteDist m a b + r) + 1)) := by
  let d := torusSiteDist m a b
  let ball : ZMod m → ℕ → Finset (ZMod m) := fun z k => Finset.univ.filter fun y => zmodDist m z y ≤ k
  have hball : ∀ z k, (ball z k).card ≤ 2 * k + 1 := fun z k => zmodDist_ball_card_le m z k
  have hsub : (Finset.univ.filter fun Y => ∃ c ∈ boxPath m a b, torusSiteDist m c Y ≤ r) ⊆
      ((ball a.1 (d + r) ×ˢ ball a.2 r) ∪ (ball a.1 (d + r) ×ˢ ball b.2 r)) ∪
        ((ball a.1 r ×ˢ ball a.2 (d + r)) ∪ (ball b.1 r ×ˢ ball a.2 (d + r))) := by
    intro Y hY
    obtain ⟨c, hc, hd⟩ := (Finset.mem_filter.1 hY).2
    have e : zmodDist m c.1 Y.1 + zmodDist m c.2 Y.2 ≤ r := hd
    have t1 := zmodDist_triangle m a.1 c.1 Y.1
    have t2 := zmodDist_triangle m a.2 c.2 Y.2
    have hdd : zmodDist m a.1 b.1 + zmodDist m a.2 b.2 = d := rfl
    have mem : ∀ (z : ZMod m) (k : ℕ) (y : ZMod m), y ∈ ball z k ↔ zmodDist m z y ≤ k := fun z k y => by
      simp [ball]
    simp only [Finset.mem_union, Finset.mem_product, mem]
    rcases (Finset.mem_filter.1 hc).2 with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
    · have := hit_btw_dist h1; rw [h2] at e; left; left; constructor <;> omega
    · have := hit_btw_dist h1; rw [h2] at e; left; right; constructor <;> omega
    · have := hit_btw_dist h1; rw [h2] at e; right; left; constructor <;> omega
    · have := hit_btw_dist h1; rw [h2] at e; right; right; constructor <;> omega
  have hp : ∀ z z' k k', (ball z k ×ˢ ball z' k').card ≤ (2 * k + 1) * (2 * k' + 1) := fun z z' k k' => by
    rw [Finset.card_product]; exact Nat.mul_le_mul (hball z k) (hball z' k')
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    ((Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)).trans ?_))
  have h1 := hp a.1 a.2 (d + r) r
  have h2 := hp a.1 b.2 (d + r) r
  have h3 := hp a.1 a.2 r (d + r)
  have h4 := hp b.1 a.2 r (d + r)
  have h5 : (2 * (d + r) + 1) * (2 * r + 1) = (2 * r + 1) * (2 * (d + r) + 1) := Nat.mul_comm _ _
  rw [h5] at h1 h2
  change _ ≤ 4 * ((2 * r + 1) * (2 * (d + r) + 1))
  omega

/-! ### 4. Records -/

/-- A record of load `s` contains few centers whose balls of radius `2 ρ` cover all centers. -/
lemma hit_net {n R ρ s : ℕ} [NeZero n] {Z : Finset (TorusSite n)} (hs : Z.card ≤ s)
    (hc : ∀ u ∈ Z, ∀ v ∈ Z, Relation.ReflTransGen
      (fun a b => a ∈ Z ∧ b ∈ Z ∧ torusSiteDist n a b ≤ 16 * R) u v) :
    ∃ N ⊆ Z, (∀ z ∈ Z, ∃ w ∈ N, torusSiteDist n w z ≤ 2 * ρ) ∧ (N.card ≤ 1 ∨ N.card * ρ ≤ 16 * R * s) := by
  let good : Finset (Finset (TorusSite n)) := Z.powerset.filter fun N =>
    ∀ u ∈ N, ∀ v ∈ N, u ≠ v → 2 * ρ < torusSiteDist n u v
  have hne : good.Nonempty := ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, by simp⟩⟩
  obtain ⟨N, hN, hmax⟩ := Finset.exists_max_image good Finset.card hne
  obtain ⟨hNZ, hsep⟩ := Finset.mem_filter.1 hN
  rw [Finset.mem_powerset] at hNZ
  refine ⟨N, hNZ, fun z hz => ?_, ?_⟩
  · by_contra hno
    push Not at hno
    have hzN : z ∉ N := fun h => by
      have := hno z h; rw [torusSiteDist_self] at this; omega
    have hins : insert z N ∈ good := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset hz hNZ), ?_⟩
      intro u hu v hv huv
      rcases Finset.mem_insert.1 hu with hu | hu <;> rcases Finset.mem_insert.1 hv with hv | hv
      · exact absurd (hu.trans hv.symm) huv
      · rw [hu, torusSiteDist_symm]; exact hno v hv
      · rw [hv]; exact hno u hu
      · exact hsep u hu v hv huv
    have := hmax _ hins
    rw [Finset.card_insert_of_notMem hzN] at this
    omega
  · by_cases h1 : N.card ≤ 1
    · exact Or.inl h1
    · right
      let B : TorusSite n → Finset (TorusSite n) := fun w => Z.filter fun z => torusSiteDist n w z ≤ ρ
      have hBcard : ∀ w ∈ N, ρ ≤ 16 * R * (B w).card := by
        intro w hw
        obtain ⟨w', hw', hne'⟩ : ∃ w' ∈ N, w' ≠ w := by
          by_contra hall
          push Not at hall
          exact h1 (Finset.card_le_one.2 fun a ha b hb => (hall a ha).trans (hall b hb).symm)
        have hwB : w ∈ B w := Finset.mem_filter.2 ⟨hNZ hw, by rw [torusSiteDist_self]; exact Nat.zero_le _⟩
        have hpos : 1 ≤ (B w).card := Finset.card_pos.2 ⟨w, hwB⟩
        have key : ∀ v, Relation.ReflTransGen
            (fun a b => a ∈ Z ∧ b ∈ Z ∧ torusSiteDist n a b ≤ 16 * R) w v →
            ρ ≤ 16 * R * (B w).card ∨ Relation.ReflTransGen
              (fun a b => a ∈ B w ∧ b ∈ B w ∧ torusSiteDist n a b ≤ 16 * R) w v := by
          intro v hv
          induction hv with
          | refl => exact Or.inr Relation.ReflTransGen.refl
          | @tail b c _ hbc ih =>
            rcases ih with ih | ih
            · exact Or.inl ih
            · obtain ⟨hbB, hdb⟩ := dist_le_of_chain (torusSiteDist n) (torusSiteDist_self n)
                (torusSiteDist_symm n) (torusSiteDist_triangle n) (B w) (16 * R) hwB ih
              by_cases hcρ : torusSiteDist n w c ≤ ρ
              · exact Or.inr (ih.tail ⟨hbB, Finset.mem_filter.2 ⟨hbc.2.1, hcρ⟩, hbc.2.2⟩)
              · left
                have h2 := torusSiteDist_triangle n w b c
                have h3 : 16 * R * ((B w).card - 1) + 16 * R = 16 * R * (B w).card := by
                  obtain ⟨k, hk⟩ : ∃ k, (B w).card = k + 1 := ⟨(B w).card - 1, by omega⟩
                  rw [hk, Nat.add_sub_cancel]; ring
                have h4 := hbc.2.2
                omega
        rcases key w' (hc w (hNZ hw) w' (hNZ hw')) with h | h
        · exact h
        · exfalso
          have h2 := (dist_le_of_chain (torusSiteDist n) (torusSiteDist_self n)
            (torusSiteDist_symm n) (torusSiteDist_triangle n) (B w) (16 * R) hwB h).1
          have h3 := (Finset.mem_filter.1 h2).2
          have h4 := hsep w hw w' hw' hne'.symm
          omega
      have hdisj : (N : Set (TorusSite n)).PairwiseDisjoint B := by
        intro u hu v hv huv
        refine Finset.disjoint_left.2 fun z hz hz' => ?_
        have h2 := (Finset.mem_filter.1 hz).2
        have h3 := (Finset.mem_filter.1 hz').2
        have h4 := torusSiteDist_triangle n u z v
        rw [torusSiteDist_symm n z v] at h4
        have h5 := hsep u hu v hv huv
        omega
      calc N.card * ρ = ∑ _w ∈ N, ρ := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ w ∈ N, 16 * R * (B w).card := Finset.sum_le_sum hBcard
        _ = 16 * R * (N.biUnion B).card := by rw [Finset.card_biUnion hdisj, Finset.mul_sum]
        _ ≤ 16 * R * s := Nat.mul_le_mul_left _ ((Finset.card_le_card
            (Finset.biUnion_subset.2 fun w _ => Finset.filter_subset _ _)).trans hs)

/-- The coarse sites near the blocks of a set with a record of load `s`: at most
`(16 R' + 1)² (32 s / L + 32)` of them, and their distances are of order `R' (1 + s / L)`. -/
lemma hit_record_cover {m L R R' s : ℕ} [NeZero m] [NeZero L] (hL : 32 ≤ L) (hR3 : 3 ≤ R') (hR1 : R' ≤ R)
    (hR2 : R ≤ 2 * R') {U : Finset (TorusSite (m * L))} (hU : TorusRecord (m * L) R U s) :
    (Finset.univ.filter fun Y => ∃ y ∈ U.image (blockOfFine m L), torusSiteDist m y Y ≤ R').card ≤
        (16 * R' + 1) ^ 2 * (32 * (s / L) + 32) ∧
      ∀ x ∈ U, ∀ Y, (∃ y ∈ U.image (blockOfFine m L), torusSiteDist m y Y ≤ R') →
        torusSiteDist m (blockOfFine m L x) Y ≤ R' * (2 * (32 * (s / L) + 32)) ∧
        torusSiteDist m (blockOfFine m L x) Y ≤ R' * (s + 2) := by
  have hLpos : 0 < L := by omega
  constructor
  · obtain ⟨Z, h1, h2, h3⟩ := hU
    obtain ⟨N, hNZ, hcov, hcard⟩ := hit_net (ρ := R * L) h1 h3
    have hsub : (Finset.univ.filter fun Y => ∃ y ∈ U.image (blockOfFine m L), torusSiteDist m y Y ≤ R') ⊆
        N.biUnion fun w => Finset.univ.filter fun Y => torusSiteDist m (blockOfFine m L w) Y ≤ 8 * R' := by
      intro Y hY
      obtain ⟨y, hy, hyY⟩ := (Finset.mem_filter.1 hY).2
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨z, hz, hxz⟩ := h2 x hx
      obtain ⟨w, hw, hwz⟩ := hcov z hz
      refine Finset.mem_biUnion.2 ⟨w, hw, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      have t1 := torusSiteDist_triangle (m * L) w z x
      rw [torusSiteDist_symm (m * L) z x] at t1
      have t4 := hit_block_dist w x
      have t5 := torusSiteDist_triangle m (blockOfFine m L w) (blockOfFine m L x) Y
      have t6 : torusSiteDist (m * L) w x ≤ 2 * (R * L) + 8 * R := by omega
      have t7 : torusSiteDist (m * L) w x / L ≤ 2 * R + R / 4 + 1 := by
        refine Nat.div_le_of_le_mul (t6.trans ?_)
        have h4 := Nat.div_add_mod R 4
        have h5 := Nat.mod_lt R (show 0 < 4 by norm_num)
        have h6 : 32 * (R / 4 + 1) ≤ L * (R / 4 + 1) := Nat.mul_le_mul_right _ hL
        have h7 : L * (2 * R + R / 4 + 1) = 2 * (R * L) + L * (R / 4 + 1) := by ring
        rw [h7]; omega
      omega
    have hN : N.card ≤ 32 * (s / L) + 32 := by
      rcases hcard with h | h
      · omega
      · have h4 : N.card * L ≤ 16 * s := by
          have h5 : R * (N.card * L) ≤ R * (16 * s) := by nlinarith
          exact Nat.le_of_mul_le_mul_left h5 (by omega)
        have h6 := Nat.lt_mul_div_succ s hLpos
        have h7 : N.card * L < (16 * (s / L) + 16) * L := by nlinarith
        have h8 := Nat.lt_of_mul_lt_mul_right h7
        omega
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ N.card * (16 * R' + 1) ^ 2 := Finset.card_biUnion_le_card_mul _ _ _ fun w _ => by
          have h := torusSiteDist_ball_card_le m (blockOfFine m L w) (8 * R')
          rwa [show 2 * (8 * R') + 1 = 16 * R' + 1 by ring] at h
      _ ≤ (32 * (s / L) + 32) * (16 * R' + 1) ^ 2 := Nat.mul_le_mul_right _ hN
      _ = _ := Nat.mul_comm _ _
  · intro x hx Y hY
    obtain ⟨y, hy, hyY⟩ := hY
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hy
    have h1 := hU.dist_le hx hx'
    have h2 := hit_block_dist x x'
    have h3 := torusSiteDist_triangle m (blockOfFine m L x) (blockOfFine m L x') Y
    have h4 : torusSiteDist (m * L) x x' ≤ 32 * R' * s := h1.trans (by nlinarith)
    have h5 : torusSiteDist (m * L) x x' / L ≤ R' * (32 * (s / L) + 32) := by
      refine Nat.div_le_of_le_mul (h4.trans ?_)
      have h6 := (Nat.lt_mul_div_succ s hLpos).le
      calc 32 * R' * s ≤ 32 * R' * (L * (s / L + 1)) := Nat.mul_le_mul_left _ h6
        _ = L * (R' * (32 * (s / L) + 32)) := by ring
    have h7 : torusSiteDist (m * L) x x' / L ≤ R' * s := by
      refine Nat.div_le_of_le_mul (h4.trans ?_)
      nlinarith [Nat.mul_le_mul_right (R' * s) hL]
    have h8 : R' * (2 * (32 * (s / L) + 32)) = 2 * (R' * (32 * (s / L) + 32)) := by ring
    have h9 : R' * 32 ≤ R' * (32 * (s / L) + 32) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    have h10 : R' * (s + 2) = R' * s + 2 * R' := by ring
    constructor <;> omega

end PCMMassGap
