module

public import SpontaneousStochasticity.UniformRates.Whitney.Faces
import Mathlib.Analysis.Calculus.MeanValue

/-! # Uniform first derivative estimates for the differences of face cutoffs -/

public section

namespace SpontaneousStochasticity.UniformRates.Whitney

open Homogenization Real Set
open scoped NNReal

variable {d : ℕ}

/-- The factor common to all the cells at one depth. -/
@[expose] noncomputable def layer (M : ℕ+) (n : ℤ) : Vec d → ℝ :=
  faceCutoff M n - faceCutoff M (n + 1)

private theorem transition_lipschitz : ∃ K : ℝ≥0, LipschitzWith K smoothTransition := by
  obtain ⟨K, hK⟩ := (smoothTransition.contDiff (n := 1)).contDiffOn.exists_lipschitzOnWith
    (by norm_num) (convex_Icc (0 : ℝ) 1) isCompact_Icc
  refine ⟨K, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  let p := projIcc (0 : ℝ) 1 zero_le_one
  have hp : dist (p x : ℝ) (p y : ℝ) ≤ dist x y := by
    change dist (p x) (p y) ≤ _
    simpa only [p, NNReal.coe_one, one_mul] using
      (LipschitzWith.projIcc (zero_le_one : (0 : ℝ) ≤ 1)).dist_le_mul x y
  have ht := (hK.dist_le_mul _ (p x).2 _ (p y).2).trans
    (mul_le_mul_of_nonneg_left hp K.coe_nonneg)
  simpa only [p, smoothTransition.projIcc] using ht

private theorem mul_change {a b c e : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (he : e ∈ Icc (0 : ℝ) 1) :
    |a * b - c * e| ≤ |b - e| + |a - c| := by
  rw [show a * b - c * e = a * (b - e) + (a - c) * e by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha.1, abs_of_nonneg he.1]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) ha.2)
    (mul_le_of_le_one_right (abs_nonneg _) he.2)

private theorem prod_change (f g : Fin d → ℝ) (s : Finset (Fin d)) {B : ℝ}
    (hf : ∀ i, f i ∈ Icc (0 : ℝ) 1) (hg : ∀ i, g i ∈ Icc (0 : ℝ) 1)
    (h : ∀ i, |f i - g i| ≤ B) :
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤ s.card * B := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (mul_change (hf i) ⟨Finset.prod_nonneg fun j _ => (hg j).1,
      Finset.prod_le_one₀ (fun j _ => (hg j).1) (fun j _ => (hg j).2)⟩).trans
        (add_le_add ih (h i))

private theorem pair_bounds (u v : ℝ) :
    smoothTransition u * smoothTransition v ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    (mul_le_of_le_one_left (smoothTransition.nonneg _) (smoothTransition.le_one _)).trans
      (smoothTransition.le_one _)⟩

private theorem face_change {K : ℝ≥0} (hK : LipschitzWith K smoothTransition)
    (M : ℕ+) (n : ℤ) (x y : Vec d) :
    |faceCutoff M n x - faceCutoff M n y| ≤
      d * (2 * K * (3 : ℝ) ^ (-n) * dist x y) := by
  let a := (3 : ℝ) ^ (-n)
  let b := (3 : ℝ) ^ (M : ℕ) / 2
  have bound (u v : ℝ) (h : |u - v| ≤ dist x y) :
      |smoothTransition (a*u-4) - smoothTransition (a*v-4)| ≤ K * a * dist x y := by
    have hh := hK.dist_le_mul (a*u-4) (a*v-4)
    rw [Real.dist_eq, Real.dist_eq, sub_sub_sub_cancel_right, ← mul_sub, abs_mul,
      abs_of_nonneg (show 0 ≤ a by unfold a; positivity), ← mul_assoc] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left h (by unfold a; positivity))
  unfold faceCutoff
  refine (prod_change _ _ _ (B := K * a * dist x y + K * a * dist x y)
    (fun _ => pair_bounds _ _) (fun _ => pair_bounds _ _) ?_).trans_eq ?_
  · intro j
    have hj := dist_le_pi_dist x y j
    rw [Real.dist_eq] at hj
    refine (mul_change ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
      ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩).trans (add_le_add
        (bound (b + x j) (b + y j) ?_) (bound (b - x j) (b - y j) ?_))
    · rwa [add_sub_add_left_eq_sub]
    · rwa [sub_sub_sub_cancel_left, abs_sub_comm]
  · rw [Finset.card_univ, Fintype.card_fin]
    unfold a
    ring

private theorem face_smooth (M : ℕ+) (n : ℤ) : ContDiff ℝ 1 (faceCutoff (d := d) M n) := by
  unfold faceCutoff
  apply contDiff_prod
  intro i _
  apply ContDiff.mul <;> apply (smoothTransition.contDiff (n := 1)).comp <;> fun_prop

theorem layer_smooth (M : ℕ+) (n : ℤ) : ContDiff ℝ 1 (layer (d := d) M n) :=
  (face_smooth M n).sub (face_smooth M (n+1))

/-- The derivative multiplied by the side length is bounded in terms of dimension. -/
theorem layer_derivative (d : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (M : ℕ+) (n : ℤ) (x : Vec d),
      ‖fderiv ℝ (layer M n) x‖ ≤ L / 3 ^ n := by
  obtain ⟨K, hK⟩ := transition_lipschitz
  refine ⟨4 * d * K, by positivity, fun M n x => ?_⟩
  apply norm_fderiv_le_of_lipschitz ℝ (C := ⟨4 * d * K / 3 ^ n, by positivity⟩)
  apply LipschitzWith.of_dist_le_mul
  intro u v
  change dist (faceCutoff M n u - faceCutoff M (n+1) u)
    (faceCutoff M n v - faceCutoff M (n+1) v) ≤ 4 * d * K / (3 : ℝ) ^ n * dist u v
  rw [Real.dist_eq, sub_sub_sub_comm]
  have hm := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega : -(n+1) ≤ -n)
  have he := (face_change hK M (n+1) u v).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2 * (K : ℝ))) dist_nonneg)
        (Nat.cast_nonneg d))
  refine (abs_sub _ _).trans ((add_le_add (face_change hK M n u v) he).trans_eq ?_)
  rw [zpow_neg]
  ring

end SpontaneousStochasticity.UniformRates.Whitney
