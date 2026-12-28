module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import SpontaneousStochasticity.Viscous.Data.Series

/-! # Summing the shell bounds around a triadic scale -/

public section

namespace SpontaneousStochasticity.Modulus

private noncomputable def scaleWeight (e : ℝ) (p : ℤ) : ℝ :=
  (1 + (p.natAbs : ℝ)) * (3 : ℝ) ^ (e * (p : ℝ))

private noncomputable def splitWeight (gamma : ℝ) (p : ℤ) : ℝ :=
  if p < 0 then 2 * scaleWeight gamma p else scaleWeight (gamma - 1) p

private theorem splitWeight_nonneg (gamma : ℝ) (p : ℤ) : 0 ≤ splitWeight gamma p := by
  unfold splitWeight
  split <;> unfold scaleWeight <;> positivity

private theorem splitWeight_summable {gamma : ℝ} (hg : 0 < gamma) (hg₁ : gamma < 1) :
    Summable (splitWeight gamma) := by
  apply Summable.of_nat_of_neg_add_one
  · convert Viscous.anchoredStream_summable_shellWeight (sub_neg.mpr hg₁) 1 using 1
    ext m
    simp only [splitWeight, ite_eq_right (not_lt_of_ge (Int.natCast_nonneg m)), scaleWeight,
      Int.natAbs_natCast, Int.cast_natCast]
  · have hs := ((summable_nat_add_iff 1).2
      (Viscous.anchoredStream_summable_shellWeight (neg_neg_of_pos hg) 1)).mul_left 2
    refine hs.congr fun m => ?_
    have hm : (0 : ℤ) < (m : ℤ) + 1 := by omega
    unfold splitWeight
    rw [ite_eq_left (neg_lt_zero.mpr hm)]
    simp only [scaleWeight, show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by exact_mod_cast rfl,
      Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Int.cast_natCast, mul_neg, ← neg_mul]

private theorem sqrt_shift_le {ell : ℝ} (hell : 1 ≤ ell) (N p : ℤ) :
    Real.sqrt (ell + ((N + p).natAbs : ℝ)) ≤
      Real.sqrt (ell + (N.natAbs : ℝ)) * (1 + (p.natAbs : ℝ)) := by
  have hp : (0 : ℝ) ≤ p.natAbs := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ N.natAbs := Nat.cast_nonneg _
  have hnp : ((N + p).natAbs : ℝ) ≤ (N.natAbs : ℝ) + (p.natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_add_le N p
  have hmul := mul_nonneg (show 0 ≤ ell + (N.natAbs : ℝ) - 1 by linarith only [hell, hn]) hp
  calc
    _ ≤ Real.sqrt ((ell + (N.natAbs : ℝ)) * (1 + (p.natAbs : ℝ))) := by
      apply Real.sqrt_le_sqrt
      linarith only [hnp, hmul, show (ell + (N.natAbs : ℝ)) * (1 + (p.natAbs : ℝ)) =
        ell + N.natAbs + p.natAbs + (ell + (N.natAbs : ℝ) - 1) * (p.natAbs : ℝ) by ring]
    _ ≤ _ := by
      rw [Real.sqrt_mul (by linarith only [hell, hn])]
      exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_self_iff.2 (Or.inr (le_add_of_nonneg_right hp))) (Real.sqrt_nonneg _)

private theorem rpow_add_index (e : ℝ) (N p : ℤ) :
    (3 : ℝ) ^ (e * ((N + p : ℤ) : ℝ)) =
      (3 : ℝ) ^ (e * (N : ℝ)) * (3 : ℝ) ^ (e * (p : ℝ)) := by
  rw [Int.cast_add, mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 3)]

private theorem splitWeight_bound {gamma A ell r : ℝ} (hA : 0 ≤ A) (hell : 1 ≤ ell)
    (N : ℤ) (hr : 0 ≤ r) (hrN : r ≤ (3 : ℝ) ^ (N : ℝ))
    {u : ℤ → ℝ}
    (hv : ∀ n : ℤ, u n ≤ 2 * A * Real.sqrt (ell + n.natAbs) * (3 : ℝ) ^ (gamma * (n : ℝ)))
    (hd : ∀ n : ℤ, u n ≤ A * Real.sqrt (ell + n.natAbs) *
      (3 : ℝ) ^ ((gamma - 1) * (n : ℝ)) * r)
    (p : ℤ) :
    u (N + p) ≤ (A * Real.sqrt (ell + N.natAbs) * (3 : ℝ) ^ (gamma * (N : ℝ))) *
      splitWeight gamma p := by
  have hw := sqrt_shift_le hell N p
  unfold splitWeight scaleWeight
  split_ifs with hp
  · calc
      _ ≤ _ := hv (N + p)
      _ ≤ 2 * A * (Real.sqrt (ell + N.natAbs) * (1 + (p.natAbs : ℝ))) *
          ((3 : ℝ) ^ (gamma * (N : ℝ)) * (3 : ℝ) ^ (gamma * (p : ℝ))) := by
        rw [← rpow_add_index]
        gcongr
      _ = _ := by ring
  · have hpow : (3 : ℝ) ^ ((gamma - 1) * (N : ℝ)) * (3 : ℝ) ^ (N : ℝ) =
        (3 : ℝ) ^ (gamma * (N : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      congr 1
      ring
    calc
      _ ≤ _ := hd (N + p)
      _ ≤ A * (Real.sqrt (ell + N.natAbs) * (1 + (p.natAbs : ℝ))) *
          ((3 : ℝ) ^ ((gamma - 1) * (N : ℝ)) * (3 : ℝ) ^ ((gamma - 1) * (p : ℝ))) *
          (3 : ℝ) ^ (N : ℝ) := by
        rw [← rpow_add_index]
        gcongr
      _ = _ := by rw [← hpow]; ring

/-- The sum of the shell increment bounds, split at any scale no smaller than
the observation distance. The constant is independent of the split and of the
observation radius. -/
theorem sum_shell_increments {gamma : ℝ} (hg : 0 < gamma) (hg₁ : gamma < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A ell r : ℝ}, 0 ≤ A → 1 ≤ ell → 0 ≤ r →
      ∀ N : ℤ, r ≤ (3 : ℝ) ^ (N : ℝ) →
      ∀ u : ℤ → ℝ, (∀ n, 0 ≤ u n) →
      (∀ n : ℤ, u n ≤ 2 * A * Real.sqrt (ell + n.natAbs) * (3 : ℝ) ^ (gamma * (n : ℝ))) →
      (∀ n : ℤ, u n ≤ A * Real.sqrt (ell + n.natAbs) *
        (3 : ℝ) ^ ((gamma - 1) * (n : ℝ)) * r) →
      Summable u ∧ (∑' n, u n) ≤
        C * A * Real.sqrt (ell + N.natAbs) * (3 : ℝ) ^ (gamma * (N : ℝ)) := by
  have hw := splitWeight_summable hg hg₁
  refine ⟨1 + ∑' p, splitWeight gamma p, ?_, ?_⟩
  · have h : 0 ≤ ∑' p, splitWeight gamma p := tsum_nonneg (splitWeight_nonneg gamma)
    linarith only [h]
  intro A ell r hA hell hr N hrN u hu hv hd
  let e : ℤ ≃ ℤ := Equiv.addLeft N
  let B := A * Real.sqrt (ell + N.natAbs) * (3 : ℝ) ^ (gamma * (N : ℝ))
  have hB : 0 ≤ B := by unfold B; positivity
  have hmajor (p : ℤ) : u (e p) ≤ B * splitWeight gamma p :=
    splitWeight_bound hA hell N hr hrN hv hd p
  have hs : Summable (u ∘ e) :=
    Summable.of_nonneg_of_le (fun p => hu (e p)) hmajor (hw.mul_left B)
  refine ⟨e.summable_iff.1 hs, ?_⟩
  rw [← e.tsum_eq u]
  calc
    _ ≤ ∑' p, B * splitWeight gamma p := hs.tsum_le_tsum hmajor (hw.mul_left B)
    _ = B * ∑' p, splitWeight gamma p := tsum_mul_left
    _ ≤ B * (1 + ∑' p, splitWeight gamma p) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hB
    _ = _ := by unfold B; ring

end SpontaneousStochasticity.Modulus
