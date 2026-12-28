module

public import SpontaneousStochasticity.CoarseObservables.UniformAggregates
import Homogenization.Deterministic.MultiscaleQuantitiesBasic.Foundation.Geometric
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Lattice

/-! # Continuity of finite maxima and the two depth aggregations -/

public section

namespace SpontaneousStochasticity.CoarseObservables

open Filter
open Homogenization.Book.Ch02 (finsetSupReal geometricWeight)
open scoped Topology

variable {X I : Type*} [TopologicalSpace X]

theorem continuous_cutoff_finsetSupReal (D : Finset I) (hD : D.Nonempty)
    (F : I → X → ℝ) (hF : ∀ i ∈ D, Continuous (F i)) :
    Continuous (fun x => finsetSupReal D (fun i => F i x)) := by
  refine (Continuous.finset_sup'_apply hD hF).congr ?_
  intro x
  unfold finsetSupReal
  let G := fun i => F i x
  change D.sup' hD G = sSup (G '' (↑D : Set I))
  refine le_antisymm ?_ ?_
  · apply Finset.sup'_le
    intro i hi
    exact le_csSup ((D.finite_toSet.image G).bddAbove) ⟨i, hi, rfl⟩
  · apply csSup_le ((Finset.coe_nonempty.mpr hD).image G)
    rintro r ⟨i, hi, rfl⟩
    exact Finset.le_sup' G hi

/-- Continuity of the geometric endpoint aggregation with positive decay. -/
theorem continuous_cutoff_depth_sup (s : ℝ) (hs : 0 < s)
    (H : ℕ → X → ℝ) (hH : ∀ n, Continuous (H n)) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ n x, 0 ≤ H n x ∧ H n x ≤ C) :
    Continuous (fun x => ⨆ n : ℕ, Real.rpow 3 (-s * (n : ℝ)) * H n x) := by
  let t := (3 : ℝ) ^ (-s)
  have ht : 0 ≤ t := Real.rpow_nonneg (by norm_num) _
  have ht₁ : t < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hs)
  have he (n : ℕ) : Real.rpow 3 (-s * (n : ℝ)) = t ^ n := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3) (-s) (n : ℝ))
  simp_rw [he, ← continuousOn_univ]
  exact continuousOn_coarse_weighted_sup hC
    (fun n => ⟨pow_nonneg ht n, pow_le_one₀ ht ht₁.le⟩)
    (tendsto_pow_atTop_nhds_zero_of_lt_one ht ht₁)
    (fun n => (hH n).continuousOn) (fun n x _ => hbound n x)

/-- Continuity of the finite-exponent depth sum before taking its outer power. -/
theorem continuous_cutoff_depth_sum (s q : ℝ) (hsq : 0 < s * q)
    (r : ℝ) (hr : 0 ≤ r) (H : ℕ → X → ℝ) (hH : ∀ n, Continuous (H n))
    {C : ℝ} (hbound : ∀ n x, 0 ≤ H n x ∧ H n x ≤ C) :
    Continuous (fun x => ∑' n : ℕ, geometricWeight s q n * Real.rpow (H n x) r) := by
  rw [← continuousOn_univ]
  refine continuousOn_coarse_weighted_sum hsq
    (fun n => ((hH n).rpow_const (fun _ => Or.inr hr)).continuousOn)
    (C := Real.rpow C r) ?_
  intro n x _
  exact ⟨Real.rpow_nonneg (hbound n x).1 _,
    Real.rpow_le_rpow (hbound n x).1 (hbound n x).2 hr⟩

theorem cutoff_depth_sum_pos (s q : ℝ) (hsq : 0 < s * q)
    (r : ℝ) (hr : 0 ≤ r) (H : ℕ → ℝ) (h₀ : 0 < H 0)
    {C : ℝ} (hbound : ∀ n, 0 ≤ H n ∧ H n ≤ C) :
    0 < ∑' n : ℕ, geometricWeight s q n * Real.rpow (H n) r := by
  have hn (n : ℕ) : 0 ≤ Real.rpow (H n) r := Real.rpow_nonneg (hbound n).1 _
  have hu (n : ℕ) : Real.rpow (H n) r ≤ Real.rpow C r :=
    Real.rpow_le_rpow (hbound n).1 (hbound n).2 hr
  have hsum : Summable (fun n => geometricWeight s q n * Real.rpow (H n) r) :=
    Homogenization.summable_geometricWeight_mul_of_nonneg_of_le hsq hn hu
  exact hsum.tsum_pos (fun n => mul_nonneg (Homogenization.geometricWeight_nonneg n hsq.le) (hn n))
    0 (mul_pos (Homogenization.geometricWeight_pos 0 hsq) (Real.rpow_pos_of_pos h₀ _))

end SpontaneousStochasticity.CoarseObservables
