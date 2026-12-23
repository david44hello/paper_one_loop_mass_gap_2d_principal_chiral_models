-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionFourBase30B
import Mathlib

/-!
# Section 4: torus kernels against lattice kernels, and the fresh scalar

* A fine torus site is a coarse site together with an offset in the `L × L` block. The covariance between
  two sites, both shifted by the same coarse site, is the lattice covariance up to the winding error
  `H exp (-λ N) exp (λ |x - y|)`.
* The fresh scalar of one step is the coarse volume times one lattice number, up to a winding error
  (`v1.tex` lines 1506-1530).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-! ### Sites, shifts and distances -/

lemma latDist_nonneg_sfs (x y : LatticeSite) : 0 ≤ latDist x y := by
  unfold latDist; positivity

lemma latDist_shift_sfs (x y a : LatticeSite) :
    latDist (latAdd x a) (latAdd y a) = latDist x y := by
  unfold latDist latAdd
  have h1 : x.1 + a.1 - (y.1 + a.1) = x.1 - y.1 := by ring
  have h2 : x.2 + a.2 - (y.2 + a.2) = x.2 - y.2 := by ring
  rw [h1, h2]

/-- The shift of the lattice by `a`. -/
def latShift_sfs (a : LatticeSite) : LatticeSite ≃ LatticeSite where
  toFun := fun z => latAdd z a
  invFun := fun z => latAdd z (-a.1, -a.2)
  left_inv := fun ⟨_, _⟩ => by simp [latAdd]
  right_inv := fun ⟨_, _⟩ => by simp [latAdd]

/-- The offset `p` of a fine site in its block, as a lattice point. -/
def blockOffset_sfs {L : ℕ} (p : Fin L × Fin L) : LatticeSite := ((p.1.val : ℤ), (p.2.val : ℤ))

/-- The lattice point where the fine block over the coarse torus site `Y` starts. -/
def blockCorner_sfs {m : ℕ} (L : ℕ) (Y : TorusSite m) : LatticeSite :=
  latScale (L : ℤ) (liftSite Y)

/-- Fine torus sites are pairs of a coarse torus site and an offset in the block. -/
def fineSiteEquiv_sfs (m L : ℕ) [NeZero m] [NeZero L] :
    TorusSite m × (Fin L × Fin L) ≃ TorusSite (m * L) where
  toFun := fun q =>
    (((q.1.1.val * L + q.2.1.val : ℕ) : ZMod (m * L)),
     ((q.1.2.val * L + q.2.2.val : ℕ) : ZMod (m * L)))
  invFun := fun x =>
    ((((x.1.val / L : ℕ) : ZMod m), ((x.2.val / L : ℕ) : ZMod m)),
     (⟨x.1.val % L, Nat.mod_lt _ (NeZero.pos L)⟩, ⟨x.2.val % L, Nat.mod_lt _ (NeZero.pos L)⟩))
  left_inv := by
    rintro ⟨⟨Y1, Y2⟩, ⟨p1, p2⟩⟩
    have hLpos : 0 < L := NeZero.pos L
    have hlt1 : Y1.val * L + p1.val < m * L := by have := Y1.val_lt; have := p1.isLt; nlinarith
    have hlt2 : Y2.val * L + p2.val < m * L := by have := Y2.val_lt; have := p2.isLt; nlinarith
    have hv1 : ((Y1.val * L + p1.val : ℕ) : ZMod (m * L)).val = Y1.val * L + p1.val :=
      ZMod.val_natCast_of_lt hlt1
    have hv2 : ((Y2.val * L + p2.val : ℕ) : ZMod (m * L)).val = Y2.val * L + p2.val :=
      ZMod.val_natCast_of_lt hlt2
    have hdiv1 : (Y1.val * L + p1.val) / L = Y1.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hLpos, Nat.div_eq_of_lt p1.isLt, add_zero]
    have hdiv2 : (Y2.val * L + p2.val) / L = Y2.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hLpos, Nat.div_eq_of_lt p2.isLt, add_zero]
    have hmod1 : (Y1.val * L + p1.val) % L = p1.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p1.isLt]
    have hmod2 : (Y2.val * L + p2.val) % L = p2.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p2.isLt]
    exact Prod.ext
      (Prod.ext (by dsimp only; rw [hv1, hdiv1, ZMod.natCast_zmod_val])
        (by dsimp only; rw [hv2, hdiv2, ZMod.natCast_zmod_val]))
      (Prod.ext (Fin.ext (by dsimp only; rw [hv1, hmod1]))
        (Fin.ext (by dsimp only; rw [hv2, hmod2])))
  right_inv := by
    rintro ⟨x1, x2⟩
    have hd1 : x1.val / L < m := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq x1.val_lt (mul_comm m L))
    have hd2 : x2.val / L < m := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq x2.val_lt (mul_comm m L))
    have hv1 : ((x1.val / L : ℕ) : ZMod m).val = x1.val / L := ZMod.val_natCast_of_lt hd1
    have hv2 : ((x2.val / L : ℕ) : ZMod m).val = x2.val / L := ZMod.val_natCast_of_lt hd2
    have hrec1 : (x1.val / L) * L + x1.val % L = x1.val := by
      rw [mul_comm]; exact Nat.div_add_mod x1.val L
    have hrec2 : (x2.val / L) * L + x2.val % L = x2.val := by
      rw [mul_comm]; exact Nat.div_add_mod x2.val L
    exact Prod.ext
      (by dsimp only; rw [hv1, hrec1, ZMod.natCast_zmod_val])
      (by dsimp only; rw [hv2, hrec2, ZMod.natCast_zmod_val])

lemma fineSiteEquiv_eq_proj_sfs (m L : ℕ) [NeZero m] [NeZero L] (Y : TorusSite m)
    (p : Fin L × Fin L) :
    fineSiteEquiv_sfs m L (Y, p) =
      projTorus (m * L) (latAdd (blockOffset_sfs p) (blockCorner_sfs L Y)) := by
  ext <;> dsimp only [fineSiteEquiv_sfs, Equiv.coe_fn_mk, projTorus, latAdd, latScale, liftSite,
      blockOffset_sfs, blockCorner_sfs] <;>
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_mul] <;> ring

/-- A sum over the fine torus is a sum over coarse sites and offsets. -/
lemma sum_fine_eq_sfs (m L : ℕ) [NeZero m] [NeZero L] (f : TorusSite (m * L) → ℝ) :
    ∑ i : TorusSite (m * L), f i =
      ∑ Y : TorusSite m, ∑ p : Fin L × Fin L,
        f (projTorus (m * L) (latAdd (blockOffset_sfs p) (blockCorner_sfs L Y))) := by
  rw [← (fineSiteEquiv_sfs m L).sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun p _ => by
    rw [fineSiteEquiv_eq_proj_sfs]

/-- Two offsets in one block are at distance at most `2 L`. -/
lemma latDist_blockOffset_le_sfs {L : ℕ} (p q : Fin L × Fin L) :
    latDist (blockOffset_sfs p) (blockOffset_sfs q) ≤ 2 * (L : ℝ) := by
  unfold latDist blockOffset_sfs
  have h1 := p.1.isLt; have h2 := p.2.isLt; have h3 := q.1.isLt; have h4 := q.2.isLt
  have h : |(p.1.val : ℤ) - (q.1.val : ℤ)| + |(p.2.val : ℤ) - (q.2.val : ℤ)| ≤ 2 * (L : ℤ) := by
    rcases abs_cases ((p.1.val : ℤ) - (q.1.val : ℤ)) with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
    rcases abs_cases ((p.2.val : ℤ) - (q.2.val : ℤ)) with ⟨hb, _⟩ | ⟨hb, _⟩ <;> omega
  calc _ ≤ ((2 * (L : ℤ) : ℤ) : ℝ) := Int.cast_le.mpr h
    _ = 2 * (L : ℝ) := by push_cast; ring

/-! ### Kernels on the torus and on the lattice -/

/-- The torus covariance of two sites shifted by one coarse site, against the lattice covariance. -/
lemma torusC_shift_sub_le_sfs {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m]
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_C : lam ≤ fam.m_C / 2) (Y : TorusSite m)
    (x y : LatticeSite) :
    |torusC fam h m (projTorus (m * L) (latAdd x (blockCorner_sfs L Y)))
        (projTorus (m * L) (latAdd y (blockCorner_sfs L Y))) - fam.C_ker h x y| ≤
      covEnvConst fam * Real.exp (-lam * ((m * L : ℕ) : ℝ)) * Real.exp (lam * latDist x y) := by
  have h1 := torusC_sub_inf_unrestricted_le hL fam h m hlam_pos hlam_C
    (latAdd x (blockCorner_sfs L Y)) (latAdd y (blockCorner_sfs L Y))
  have h2 : fam.C_ker h (latAdd x (blockCorner_sfs L Y)) (latAdd y (blockCorner_sfs L Y)) =
      fam.C_ker h x y := (fam_trans_inv hL fam h).2.1 (liftSite Y) x y
  rwa [h2, latDist_shift_sfs] at h1

lemma fam_K_exp_rate_sfs {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (x : LatticeSite) {lam : ℝ} (hle : lam ≤ fam.m_op) :
    Summable (fun z : LatticeSite => |fam.K h x z| * Real.exp (lam * latDist x z)) ∧
      ∑' z : LatticeSite, |fam.K h x z| * Real.exp (lam * latDist x z) ≤ famKExpConst fam := by
  obtain ⟨hs, hb⟩ := fam_K_exp_tsum fam h x
  have hpt : ∀ z : LatticeSite, |fam.K h x z| * Real.exp (lam * latDist x z) ≤
      |fam.K h x z| * Real.exp (fam.m_op * latDist x z) := fun z =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hle (latDist_nonneg_sfs x z))) (abs_nonneg _)
  have hs' := Summable.of_nonneg_of_le (fun z => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hpt hs
  exact ⟨hs', (hs'.tsum_le_tsum hpt hs).trans hb⟩

lemma fam_K_abs_summable_sfs {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (x : LatticeSite) : Summable (fun z : LatticeSite => |fam.K h x z|) := by
  simpa using (fam_K_exp_rate_sfs fam h x (lam := 0) fam.hm_op.le).1

/-- A bounded function is summable against a row of the precision kernel. -/
lemma fam_K_mul_summable_sfs {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (x : LatticeSite) (g : LatticeSite → ℝ) {B : ℝ} (hg : ∀ z, |g z| ≤ B) :
    Summable (fun z : LatticeSite => fam.K h x z * g z) :=
  Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun z => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hg z) (abs_nonneg _))
    ((fam_K_abs_summable_sfs fam h x).mul_right B))

/-- A row of the torus precision applied to a torus function is the lattice row applied to the
periodic function, also after a common shift. -/
lemma torusK_sum_lift_sfs {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h n : ℕ) [NeZero n]
    (x b : LatticeSite) (g : TorusSite n → ℝ) :
    ∑ j : TorusSite n, torusK fam h n (projTorus n (latAdd x b)) j * g j =
      ∑' z : LatticeSite, fam.K h x z * g (projTorus n (latAdd z b)) := by
  have hg : ∀ j : TorusSite n, |g j| ≤ ∑ j' : TorusSite n, |g j'| := fun j =>
    Finset.single_le_sum (f := fun j' : TorusSite n => |g j'|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)
  have h1 : ∀ i : TorusSite n, ∑ j : TorusSite n, torusK fam h n i j * g j =
      ∑' z : LatticeSite, fam.K h (liftSite i) z * g (projTorus n z) := fun i => by
    have hs : Summable (fun z : LatticeSite => fam.K h (liftSite i) z * g (projTorus n z)) :=
      fam_K_mul_summable_sfs fam h _ _ (fun z => hg (projTorus n z))
    have hs' : Summable (fun c : TorusSite n × LatticeSite =>
        fam.K h (liftSite i) (torusLatticeEquiv n c) * g (projTorus n (torusLatticeEquiv n c))) :=
      (torusLatticeEquiv n).summable_iff.mpr hs
    rw [← (torusLatticeEquiv n).tsum_eq (fun z => fam.K h (liftSite i) z * g (projTorus n z)),
      hs'.tsum_prod' (fun j => hs'.prod_factor j), tsum_fintype (β := TorusSite n)]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold torusK
    rw [← tsum_mul_right]
    refine tsum_congr fun k => ?_
    have hp : projTorus n (torusLatticeEquiv n (j, k)) = j := by
      ext <;> simp [torusLatticeEquiv, projTorus, latAdd, latScale, liftSite]
    rw [hp]; rfl
  rw [h1]
  let w : LatticeSite := latAdd x b
  let q : LatticeSite := (w.1 / (n : ℤ), w.2 / (n : ℤ))
  let a : LatticeSite := (b.1 - (n : ℤ) * q.1, b.2 - (n : ℤ) * q.2)
  have hw : latAdd (liftSite (projTorus n w)) (latScale (n : ℤ) q) = w :=
    (torusLatticeEquiv n).right_inv w
  have ha : liftSite (projTorus n w) = latAdd x a := by
    have e1 := congrArg Prod.fst hw; have e2 := congrArg Prod.snd hw
    have h1' : (liftSite (projTorus n w)).1 + (n : ℤ) * q.1 = x.1 + b.1 := e1
    have h2' : (liftSite (projTorus n w)).2 + (n : ℤ) * q.2 = x.2 + b.2 := e2
    refine Prod.ext ?_ ?_
    · change (liftSite (projTorus n w)).1 = x.1 + (b.1 - (n : ℤ) * q.1); linarith
    · change (liftSite (projTorus n w)).2 = x.2 + (b.2 - (n : ℤ) * q.2); linarith
  change ∑' z : LatticeSite, fam.K h (liftSite (projTorus n w)) z * g (projTorus n z) = _
  rw [ha, ← (latShift_sfs a).tsum_eq]
  refine tsum_congr fun z => ?_
  change fam.K h (latAdd x a) (latAdd z a) * g (projTorus n (latAdd z a)) = _
  rw [(fam_trans_inv hL fam h).1 a x z]
  congr 2
  ext <;> simp [projTorus, latAdd, a]

/-- Two bounded functions that differ by `B exp (λ |x - z|)` give nearby sums against a row of the
precision kernel. -/
lemma fam_K_tsum_sub_le_sfs {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (x : LatticeSite) (F G : LatticeSite → ℝ) {R B lam : ℝ} (hB : 0 ≤ B) (hlam : lam ≤ fam.m_op)
    (hF : ∀ z, |F z| ≤ R) (hG : ∀ z, |G z| ≤ R)
    (hd : ∀ z, |F z - G z| ≤ B * Real.exp (lam * latDist x z)) :
    |(∑' z : LatticeSite, fam.K h x z * F z) - ∑' z : LatticeSite, fam.K h x z * G z| ≤
      B * famKExpConst fam := by
  obtain ⟨hs, hb⟩ := fam_K_exp_rate_sfs fam h x hlam
  rw [← (fam_K_mul_summable_sfs fam h x F hF).tsum_sub (fam_K_mul_summable_sfs fam h x G hG)]
  have hpt : ∀ z, |fam.K h x z * F z - fam.K h x z * G z| ≤
      B * (|fam.K h x z| * Real.exp (lam * latDist x z)) := fun z => by
    rw [← mul_sub, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hd z) (abs_nonneg _)).trans_eq (by ring)
  have hsa := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hpt (hs.mul_left B)
  have h1 : |∑' z, (fam.K h x z * F z - fam.K h x z * G z)| ≤
      ∑' z, |fam.K h x z * F z - fam.K h x z * G z| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
      (f := fun z => fam.K h x z * F z - fam.K h x z * G z)
      (by simpa only [Real.norm_eq_abs] using hsa)
  refine h1.trans ((hsa.tsum_le_tsum hpt (hs.mul_left B)).trans ?_)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hb hB

/-! ### Elementary estimates -/

lemma abs_mul_sub_mul_le_sfs {a b c d H e : ℝ} (hb : |b| ≤ H) (hc : |c| ≤ H)
    (h1 : |a - c| ≤ e) (h2 : |b - d| ≤ e) : |a * b - c * d| ≤ 2 * H * e := by
  have hsplit : a * b - c * d = (a - c) * b + c * (b - d) := by ring
  have hH : 0 ≤ H := (abs_nonneg _).trans hb
  have he : 0 ≤ e := (abs_nonneg _).trans h1
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have e1 := mul_le_mul h1 hb (abs_nonneg _) he
  have e2 := mul_le_mul hc h2 (abs_nonneg _) hH
  linarith

/-- An average of bounded numbers is bounded. -/
lemma abs_avg_le_sfs {ι : Type*} [Fintype ι] (w f : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    {B : ℝ} (hf : ∀ i, |f i| ≤ B) : |∑ i, w i * f i| ≤ B :=
  calc |∑ i, w i * f i| ≤ ∑ i, |w i * f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, w i * B := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, abs_of_nonneg (hw i)]; exact mul_le_mul_of_nonneg_left (hf i) (hw i)
    _ = B := by rw [← Finset.sum_mul, hw1, one_mul]

lemma abs_avg_sub_le_sfs {ι : Type*} [Fintype ι] (w f g : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) {B : ℝ} (hfg : ∀ i, |f i - g i| ≤ B) :
    |(∑ i, w i * f i) - ∑ i, w i * g i| ≤ B := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  exact abs_avg_le_sfs w (fun i => f i - g i) hw hw1 hfg

/-- The observation part of the fresh scalar is Lipschitz in its three averages. -/
lemma obs_scalar_sub_le_sfs {J W H E u t v u' t' v' : ℝ}
    (hu : |u| ≤ H) (hu' : |u'| ≤ H) (ht : |t| ≤ H)
    (hdu : |u' - u| ≤ H * E) (hdt : |t' - t| ≤ H * E) (hdv : |v' - v| ≤ 2 * H * (H * E)) :
    |(J / 8 * (4 * u' * t' - 3 * u' ^ 2) + W / 16 * (4 * v' - 3 * u' ^ 2)) -
        (J / 8 * (4 * u * t - 3 * u ^ 2) + W / 16 * (4 * v - 3 * u ^ 2))| ≤
      (|J| / 8 + |W| / 16) * (14 * H * (H * E)) := by
  have h1 : |t' * u' - t * u| ≤ 2 * H * (H * E) := abs_mul_sub_mul_le_sfs hu' ht hdt hdu
  have h2 : |u' * u' - u * u| ≤ 2 * H * (H * E) := abs_mul_sub_mul_le_sfs hu' hu hdu hdu
  have e1 : |4 * (t' * u' - t * u) - 3 * (u' * u' - u * u)| ≤ 14 * H * (H * E) := by
    rw [abs_le] at h1 h2 ⊢; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have e2 : |4 * (v' - v) - 3 * (u' * u' - u * u)| ≤ 14 * H * (H * E) := by
    rw [abs_le] at hdv h2 ⊢; constructor <;> linarith [hdv.1, hdv.2, h2.1, h2.2]
  have hsplit : (J / 8 * (4 * u' * t' - 3 * u' ^ 2) + W / 16 * (4 * v' - 3 * u' ^ 2)) -
        (J / 8 * (4 * u * t - 3 * u ^ 2) + W / 16 * (4 * v - 3 * u ^ 2)) =
      J / 8 * (4 * (t' * u' - t * u) - 3 * (u' * u' - u * u)) +
        W / 16 * (4 * (v' - v) - 3 * (u' * u' - u * u)) := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8),
    abs_of_pos (by norm_num : (0 : ℝ) < 16), add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left e1 (by positivity))
    (mul_le_mul_of_nonneg_left e2 (by positivity))

/-! ### The fresh scalar -/

/-- The fine part of the fresh scalar at one lattice site `x`. -/
noncomputable def freshSiteScalar_sfs {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (J W : ℝ) (h : ℕ) (x : LatticeSite) : ℝ :=
  J / 8 * (∑' z : LatticeSite, fam.K h x z * (fam.C_ker h x x * fam.C_ker h z z)) +
    W / 16 * (∑' z : LatticeSite, fam.K h x z * (fam.C_ker h x z * fam.C_ker h x z)) -
    W / 8 * fam.C_ker h x x

/-- The observation part of the fresh scalar at one coarse site, for a covariance `G` on the offsets
of one block. -/
noncomputable def freshObsScalar_sfs {L : ℕ} (J W : ℝ)
    (G : Fin L × Fin L → Fin L × Fin L → ℝ) : ℝ :=
  let q := smoothL5BumpWeight L
  let P : Fin L × Fin L → ℝ := fun p => ∑ p', q p' * G p p'
  let u : ℝ := ∑ p, q p * P p
  let t : ℝ := ∑ p, q p * G p p
  let v : ℝ := ∑ p, q p * (P p * P p)
  J / 8 * (4 * u * t - 3 * u ^ 2) + W / 16 * (4 * v - 3 * u ^ 2)

/-- The fresh scalar per coarse site on the whole lattice. -/
noncomputable def freshBulkScalar_sfs {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (J W : ℝ) (h : ℕ) : ℝ :=
  (∑ p : Fin L × Fin L, freshSiteScalar_sfs fam J W h (blockOffset_sfs p)) +
    freshObsScalar_sfs J W (fun p p' : Fin L × Fin L =>
      fam.C_ker h (blockOffset_sfs p) (blockOffset_sfs p'))

/-- The fine part of the fresh scalar at one torus site is close to its lattice value. -/
lemma freshSite_sub_le_sfs {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (J W : ℝ) (h m : ℕ) [NeZero m]
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_C : lam ≤ fam.m_C / 2) (hlam_op : lam ≤ fam.m_op)
    (Y : TorusSite m) (x : LatticeSite) :
    let i := projTorus (m * L) (latAdd x (blockCorner_sfs L Y))
    |(J / 8 * (∑ j : TorusSite (m * L),
          torusK fam h (m * L) i j * (torusC fam h m i i * torusC fam h m j j)) +
        W / 16 * (∑ j : TorusSite (m * L),
          torusK fam h (m * L) i j * (torusC fam h m i j * torusC fam h m i j)) -
        W / 8 * torusC fam h m i i) - freshSiteScalar_sfs fam J W h x| ≤
      ((|J| / 8 + |W| / 16) * (2 * covEnvConst fam ^ 2 * famKExpConst fam) +
        |W| / 8 * covEnvConst fam) * Real.exp (-lam * ((m * L : ℕ) : ℝ)) := by
  intro i
  set H := covEnvConst fam with hHdef
  set e := Real.exp (-lam * ((m * L : ℕ) : ℝ)) with hedef
  have hH : 0 ≤ H := covEnvConst_nonneg fam
  have he : 0 ≤ e := (Real.exp_pos _).le
  obtain ⟨hC, hCt, _⟩ := fam_C_uniform_H_bounds fam h m hlam_pos hlam_C
  have hcmp : ∀ y z : LatticeSite,
      |torusC fam h m (projTorus (m * L) (latAdd y (blockCorner_sfs L Y)))
        (projTorus (m * L) (latAdd z (blockCorner_sfs L Y))) - fam.C_ker h y z| ≤
        H * e * Real.exp (lam * latDist y z) :=
    fun y z => torusC_shift_sub_le_sfs hL fam h m hlam_pos hlam_C Y y z
  have hself : ∀ y : LatticeSite, latDist y y = 0 := fun y => by simp [latDist]
  have hdiag : ∀ y : LatticeSite,
      |torusC fam h m (projTorus (m * L) (latAdd y (blockCorner_sfs L Y)))
        (projTorus (m * L) (latAdd y (blockCorner_sfs L Y))) - fam.C_ker h y y| ≤ H * e := fun y => by
    simpa [hself y] using hcmp y y
  have h1e : ∀ z : LatticeSite, 1 ≤ Real.exp (lam * latDist x z) := fun z =>
    Real.one_le_exp (mul_nonneg hlam_pos.le (latDist_nonneg_sfs x z))
  have hprod : ∀ {a b : ℝ}, |a| ≤ H → |b| ≤ H → |a * b| ≤ H * H := fun ha hb => by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) hH
  have t1 := fam_K_tsum_sub_le_sfs fam h x
    (fun z => torusC fam h m i i *
      torusC fam h m (projTorus (m * L) (latAdd z (blockCorner_sfs L Y)))
        (projTorus (m * L) (latAdd z (blockCorner_sfs L Y))))
    (fun z => fam.C_ker h x x * fam.C_ker h z z)
    (R := H * H) (B := 2 * H * (H * e)) (lam := lam) (by positivity) hlam_op
    (fun z => hprod (hCt _ _) (hCt _ _)) (fun z => hprod (hC _ _) (hC _ _))
    (fun z => (abs_mul_sub_mul_le_sfs (hCt _ _) (hC _ _) (hdiag x) (hdiag z)).trans
      (le_mul_of_one_le_right (by positivity) (h1e z)))
  have t2 := fam_K_tsum_sub_le_sfs fam h x
    (fun z => torusC fam h m i (projTorus (m * L) (latAdd z (blockCorner_sfs L Y))) *
      torusC fam h m i (projTorus (m * L) (latAdd z (blockCorner_sfs L Y))))
    (fun z => fam.C_ker h x z * fam.C_ker h x z)
    (R := H * H) (B := 2 * H * (H * e)) (lam := lam) (by positivity) hlam_op
    (fun z => hprod (hCt _ _) (hCt _ _)) (fun z => hprod (hC _ _) (hC _ _))
    (fun z => (abs_mul_sub_mul_le_sfs (hCt _ _) (hC _ _) (hcmp x z) (hcmp x z)).trans_eq (by ring))
  rw [← torusK_sum_lift_sfs hL fam h (m * L) x (blockCorner_sfs L Y)
    (fun j => torusC fam h m i i * torusC fam h m j j)] at t1
  rw [← torusK_sum_lift_sfs hL fam h (m * L) x (blockCorner_sfs L Y)
    (fun j => torusC fam h m i j * torusC fam h m i j)] at t2
  have t3 := hdiag x
  unfold freshSiteScalar_sfs
  have hsplit : ∀ a1 a2 a3 b1 b2 b3 : ℝ,
      (J / 8 * a1 + W / 16 * a2 - W / 8 * a3) - (J / 8 * b1 + W / 16 * b2 - W / 8 * b3) =
        J / 8 * (a1 - b1) + W / 16 * (a2 - b2) - W / 8 * (a3 - b3) := fun _ _ _ _ _ _ => by ring
  rw [hsplit]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_mul, abs_mul, abs_div, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8),
    abs_of_pos (by norm_num : (0 : ℝ) < 16)]
  have s1 := mul_le_mul_of_nonneg_left t1 (show 0 ≤ |J| / 8 by positivity)
  have s2 := mul_le_mul_of_nonneg_left t2 (show 0 ≤ |W| / 16 by positivity)
  have s3 := mul_le_mul_of_nonneg_left t3 (show 0 ≤ |W| / 8 by positivity)
  calc _ ≤ |J| / 8 * (2 * H * (H * e) * famKExpConst fam) +
        |W| / 16 * (2 * H * (H * e) * famKExpConst fam) + |W| / 8 * (H * e) :=
        add_le_add (add_le_add s1 s2) s3
    _ = _ := by ring

/-- The observation part of the fresh scalar is Lipschitz in the covariance on one block. -/
lemma freshObs_sub_le_sfs {L : ℕ} (hL : 6 ≤ L) (J W : ℝ)
    (G G' : Fin L × Fin L → Fin L × Fin L → ℝ) {H E : ℝ}
    (hG : ∀ p q, |G p q| ≤ H) (hG' : ∀ p q, |G' p q| ≤ H)
    (hd : ∀ p q, |G' p q - G p q| ≤ H * E) :
    |freshObsScalar_sfs J W G' - freshObsScalar_sfs J W G| ≤
      (|J| / 8 + |W| / 16) * (14 * H * (H * E)) := by
  have hw := smoothL5BumpWeight_nonneg L hL
  have hw1 : ∑ p : Fin L × Fin L, smoothL5BumpWeight L p = 1 := smoothL5BumpWeight_sum L hL
  have hP : ∀ p, |∑ p', smoothL5BumpWeight L p' * G p p'| ≤ H := fun p =>
    abs_avg_le_sfs _ _ hw hw1 (hG p)
  have hP' : ∀ p, |∑ p', smoothL5BumpWeight L p' * G' p p'| ≤ H := fun p =>
    abs_avg_le_sfs _ _ hw hw1 (hG' p)
  have hdP : ∀ p, |(∑ p', smoothL5BumpWeight L p' * G' p p') -
      ∑ p', smoothL5BumpWeight L p' * G p p'| ≤ H * E := fun p =>
    abs_avg_sub_le_sfs _ _ _ hw hw1 (hd p)
  unfold freshObsScalar_sfs
  exact obs_scalar_sub_le_sfs (abs_avg_le_sfs _ _ hw hw1 hP) (abs_avg_le_sfs _ _ hw hw1 hP')
    (abs_avg_le_sfs _ _ hw hw1 fun p => hG p p)
    (abs_avg_sub_le_sfs _ _ _ hw hw1 hdP) (abs_avg_sub_le_sfs _ _ _ hw hw1 fun p => hd p p)
    (abs_avg_sub_le_sfs _ _ _ hw hw1 fun p =>
      abs_mul_sub_mul_le_sfs (hP' p) (hP p) (hdP p) (hdP p))

/-- The block average on the torus, in shifted block coordinates. -/
lemma torusQ_sum_sfs {L : ℕ} (hL : 6 ≤ L) [NeZero L] (m : ℕ) [NeZero m] (Y : TorusSite m)
    (f : TorusSite (m * L) → ℝ) :
    ∑ i : TorusSite (m * L), torusQ smoothL5Profile1D L m Y i * f i =
      ∑ p : Fin L × Fin L, smoothL5BumpWeight L p *
        f (projTorus (m * L) (latAdd (blockOffset_sfs p) (blockCorner_sfs L Y))) := by
  rw [torusQ_apply_eq hL m Y f]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← fineSiteEquiv_eq_proj_sfs]; rfl

/-- The fresh scalar on a torus of coarse side `m`, with explicit error constant. -/
lemma freshScalar_sub_le_sfs {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (J W : ℝ) (h m : ℕ) [NeZero m]
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_C : lam ≤ fam.m_C / 2) (hlam_op : lam ≤ fam.m_op) :
    let C := torusC fam h m
    let K := torusK fam h (m * L)
    let Q := torusQ smoothL5Profile1D L m
    let P := torusP fam h m
    let u : TorusSite m → ℝ := fun y => ∑ i : TorusSite (m * L), Q y i * P i y
    let t : TorusSite m → ℝ := fun y => ∑ i : TorusSite (m * L), Q y i * C i i
    let v : TorusSite m → ℝ := fun y => ∑ i : TorusSite (m * L), Q y i * (P i y) ^ 2
    |((J / 8) * ∑ i : TorusSite (m * L), ∑ j : TorusSite (m * L), K i j * C i i * C j j +
        (W / 16) * ∑ i : TorusSite (m * L), ∑ j : TorusSite (m * L), K i j * (C i j) ^ 2 -
        (W / 8) * ∑ i : TorusSite (m * L), C i i +
        ∑ y : TorusSite m, ((J / 8) * (4 * u y * t y - 3 * (u y) ^ 2) +
          (W / 16) * (4 * v y - 3 * (u y) ^ 2))) -
        (m : ℝ) ^ 2 * freshBulkScalar_sfs fam J W h| ≤
      ((L : ℝ) ^ 2 * ((|J| / 8 + |W| / 16) * (2 * covEnvConst fam ^ 2 * famKExpConst fam) +
          |W| / 8 * covEnvConst fam) +
        (|J| / 8 + |W| / 16) * (14 * covEnvConst fam ^ 2 * Real.exp (2 * lam * (L : ℝ)))) *
        (m : ℝ) ^ 2 * Real.exp (-lam * (m : ℝ)) := by
  intro C K Q P u t v
  set H := covEnvConst fam with hHdef
  have hH : 0 ≤ H := covEnvConst_nonneg fam
  let st: TorusSite m → Fin L × Fin L → TorusSite (m * L) := fun Y p =>
    projTorus (m * L) (latAdd (blockOffset_sfs p) (blockCorner_sfs L Y))
  let S : TorusSite (m * L) → ℝ := fun i =>
    J / 8 * (∑ j : TorusSite (m * L), K i j * (C i i * C j j)) +
      W / 16 * (∑ j : TorusSite (m * L), K i j * (C i j * C i j)) - W / 8 * C i i
  let Gt : TorusSite m → Fin L × Fin L → Fin L × Fin L → ℝ := fun Y p p' => C (st Y p) (st Y p')
  have hfine : (J / 8) * ∑ i : TorusSite (m * L), ∑ j : TorusSite (m * L), K i j * C i i * C j j +
        (W / 16) * ∑ i : TorusSite (m * L), ∑ j : TorusSite (m * L), K i j * (C i j) ^ 2 -
        (W / 8) * ∑ i : TorusSite (m * L), C i i = ∑ Y : TorusSite m, ∑ p, S (st Y p) := by
    rw [← sum_fine_eq_sfs m L S]
    dsimp only [S]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1; congr 1
    · exact Finset.sum_congr rfl fun i _ => by
        congr 1; exact Finset.sum_congr rfl fun j _ => by ring
    · exact Finset.sum_congr rfl fun i _ => by
        congr 1; exact Finset.sum_congr rfl fun j _ => by ring
  have hPst : ∀ Y p, P (st Y p) Y = ∑ p', smoothL5BumpWeight L p' * Gt Y p p' := fun Y p => by
    dsimp only [P, Gt, C]
    rw [torus_P_eq_C_Qstar hL fam h m (st Y p) Y]
    simp_rw [mul_comm (torusC fam h m (st Y p) _)]
    exact torusQ_sum_sfs hL m Y (fun z => torusC fam h m (st Y p) z)
  have hobs : ∀ Y : TorusSite m, (J / 8) * (4 * u Y * t Y - 3 * (u Y) ^ 2) +
      (W / 16) * (4 * v Y - 3 * (u Y) ^ 2) = freshObsScalar_sfs J W (Gt Y) := fun Y => by
    have hu : u Y = ∑ p, smoothL5BumpWeight L p * ∑ p', smoothL5BumpWeight L p' * Gt Y p p' := by
      dsimp only [u, Q]; rw [torusQ_sum_sfs hL m Y (fun i => P i Y)]
      exact Finset.sum_congr rfl fun p _ => by rw [← hPst Y p]
    have ht : t Y = ∑ p, smoothL5BumpWeight L p * Gt Y p p :=
      torusQ_sum_sfs hL m Y (fun i => C i i)
    have hv : v Y = ∑ p, smoothL5BumpWeight L p *
        ((∑ p', smoothL5BumpWeight L p' * Gt Y p p') * ∑ p', smoothL5BumpWeight L p' * Gt Y p p') := by
      dsimp only [v, Q]; rw [torusQ_sum_sfs hL m Y (fun i => (P i Y) ^ 2)]
      exact Finset.sum_congr rfl fun p _ => by rw [← hPst Y p, sq]
    unfold freshObsScalar_sfs
    dsimp only
    rw [hu, ht, hv]
  have hcard : (Fintype.card (TorusSite m) : ℝ) = (m : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card]; push_cast; ring
  have hcardL : (Fintype.card (Fin L × Fin L) : ℝ) = (L : ℝ) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hbulk : (m : ℝ) ^ 2 * freshBulkScalar_sfs fam J W h =
      ∑ _Y : TorusSite m, freshBulkScalar_sfs fam J W h := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have hLpos : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have hexpN : Real.exp (-lam * ((m * L : ℕ) : ℝ)) ≤ Real.exp (-lam * (m : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    push_cast
    nlinarith [mul_nonneg hlam_pos.le hm0, mul_le_mul_of_nonneg_left hLpos (mul_nonneg hlam_pos.le hm0)]
  obtain ⟨hCb, hCt, _⟩ := fam_C_uniform_H_bounds fam h m hlam_pos hlam_C
  set c1 : ℝ := (|J| / 8 + |W| / 16) * (2 * H ^ 2 * famKExpConst fam) + |W| / 8 * H with hc1
  have hKnn : 0 ≤ famKExpConst fam := le_trans (sq_nonneg fam.C_M) (le_max_right _ _)
  have hc1nn : 0 ≤ c1 := by positivity
  have hY : ∀ Y : TorusSite m,
      |((∑ p, S (st Y p)) + freshObsScalar_sfs J W (Gt Y)) - freshBulkScalar_sfs fam J W h| ≤
        ((L : ℝ) ^ 2 * c1 + (|J| / 8 + |W| / 16) * (14 * H ^ 2 * Real.exp (2 * lam * (L : ℝ)))) *
          Real.exp (-lam * (m : ℝ)) := fun Y => by
    have hs1 : |(∑ p, S (st Y p)) -
        ∑ p : Fin L × Fin L, freshSiteScalar_sfs fam J W h (blockOffset_sfs p)| ≤
        (L : ℝ) ^ 2 * (c1 * Real.exp (-lam * (m : ℝ))) := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _p : Fin L × Fin L, c1 * Real.exp (-lam * (m : ℝ)) :=
            Finset.sum_le_sum fun p _ =>
              (freshSite_sub_le_sfs hL fam J W h m hlam_pos hlam_C hlam_op Y (blockOffset_sfs p)).trans
                (mul_le_mul_of_nonneg_left hexpN hc1nn)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardL]
    have hs2 := freshObs_sub_le_sfs hL J W
      (fun p p' => fam.C_ker h (blockOffset_sfs p) (blockOffset_sfs p')) (Gt Y)
      (H := H) (E := Real.exp (2 * lam * (L : ℝ)) * Real.exp (-lam * (m : ℝ)))
      (fun p q => hCb _ _) (fun p q => hCt _ _) (fun p q => by
        refine (torusC_shift_sub_le_sfs hL fam h m hlam_pos hlam_C Y _ _).trans ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hH
        rw [mul_comm]
        refine mul_le_mul (Real.exp_le_exp.mpr ?_) hexpN (Real.exp_pos _).le (Real.exp_pos _).le
        have := mul_le_mul_of_nonneg_left (latDist_blockOffset_le_sfs p q) hlam_pos.le
        linarith)
    unfold freshBulkScalar_sfs
    rw [abs_le] at hs1 hs2 ⊢
    constructor <;> nlinarith [hs1.1, hs1.2, hs2.1, hs2.2]
  rw [hfine, Finset.sum_congr rfl fun Y _ => hobs Y, ← Finset.sum_add_distrib, hbulk,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun Y _ => hY Y).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  ring

end PCMMassGap
