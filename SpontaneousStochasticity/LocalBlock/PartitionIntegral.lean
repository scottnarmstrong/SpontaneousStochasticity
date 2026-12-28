module

public import SpontaneousStochasticity.LocalBlock.FinitePartition
import SpontaneousStochasticity.Perturb.SmoothLoad

/-! # Inserting the finite partition into the pairing integral -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Interfaces.Dirmean

/-- Inserting the translated bump partition into an integrable density.
The density may be extended by zero before applying the identity so that
the small integrals are over full fine cubes. -/
theorem localBlock_partitionIntegral {d : ℕ} (j : ℤ)
    (C : ℝ) (ψ : Vec d → ℝ) (hψ : isDirichletCellBump j C ψ)
    (z : Vec d) {R : ℝ} (hR : 0 < R)
    (f : Vec d → ℝ) (hf : IntegrableOn f (openCube z R)) :
    let b := (3 : ℝ) ^ (j - 1)
    let r := (3 : ℝ) ^ j
    let y := fun l : Fin d → ℤ => b • (fun i => (l i : ℝ))
    let Q := openCube z R
    ∃ S : Finset (Fin d → ℤ),
      (∀ l, l ∈ S ↔ (openCube (y l) r ∩ Q).Nonempty) ∧
      (∫ x in Q, f x) =
        ∑ l ∈ S, ∫ x in openCube (y l) r, ψ (x - y l) * Q.indicator f x := by
  intro b r y Q
  obtain ⟨S, hS, hsum⟩ := localBlock_finitePartition_sum j C ψ hψ z hR
  let χ (l : Fin d → ℤ) := fun x => ψ (x - y l)
  have hQr : IsOpen Q := by
    rw [show Q = openCube z R from rfl, Classical.openCube_eq_supBall z hR]
    exact Metric.isOpen_ball
  have hQm : MeasurableSet Q := hQr.measurableSet
  have hQc : IsCompact (closure Q) := by
    rw [show Q = openCube z R from rfl, Classical.closure_openCube_eq_supClosedBall z hR]
    exact isCompact_closedBall _ _
  have hint (l : Fin d → ℤ) : IntegrableOn (fun x => χ l x * f x) Q := by
    have hc : Continuous (χ l) := hψ.1.continuous.comp (continuous_id.sub continuous_const)
    obtain ⟨K, hK⟩ := hQc.exists_bound_of_continuousOn hc.continuousOn
    refine hf.bdd_mul (c := K) hc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hQm] with x hx
    exact hK x (subset_closure hx)
  have hzero (l : Fin d → ℤ) (x : Vec d) (hx : x ∉ openCube (y l) r) :
      χ l x = 0 := by
    by_contra hn
    have hm := hψ.2.2.1 (subset_tsupport _ hn)
    apply hx
    apply Set.mem_pi.2
    intro i hi
    have hmi := Set.mem_pi.1 hm i hi
    change 0 - (2 / 3 * r) / 2 < x i - y l i ∧
      x i - y l i < 0 + (2 / 3 * r) / 2 at hmi
    change y l i - r / 2 < x i ∧ x i < y l i + r / 2
    have hr : 0 < r := by dsimp [r]; positivity
    exact ⟨by linarith only [hmi.1, hr], by linarith only [hmi.2, hr]⟩
  refine ⟨S, hS, ?_⟩
  calc
    _ = ∫ x in Q, ∑ l ∈ S, χ l x * f x := by
      apply setIntegral_congr_fun hQm
      intro x hx
      change f x = ∑ l ∈ S, χ l x * f x
      rw [← Finset.sum_mul, show ∑ l ∈ S, χ l x = 1 from hsum x hx, one_mul]
    _ = ∑ l ∈ S, ∫ x in Q, χ l x * f x :=
      integral_finsetSum S (fun l _ => hint l)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro l _
      let V := openCube (y l) r
      have hVm : MeasurableSet V := by
        rw [show V = openCube (y l) r from rfl, Classical.openCube_eq_supBall _ (by dsimp [r]; positivity)]
        exact measurableSet_ball
      have he : (fun x => χ l x * Q.indicator f x) =
          Q.indicator (fun x => χ l x * f x) := by
        funext x
        by_cases hx : x ∈ Q <;> simp [hx]
      change _ = ∫ x in V, χ l x * Q.indicator f x
      rw [he, integral_indicator hQm, Measure.restrict_restrict hQm, Set.inter_comm]
      rw [← Measure.restrict_restrict hVm, ← integral_indicator hVm]
      congr 1
      funext x
      by_cases hx : x ∈ V
      · exact (Set.indicator_of_mem hx (fun x => χ l x * f x)).symm
      · rw [Set.indicator_of_notMem hx, hzero l x hx, zero_mul]

end SpontaneousStochasticity.LocalBlock
