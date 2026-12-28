module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Replacing independent coordinates one at a time -/

public section

namespace SpontaneousStochasticity.Cellpair

open MeasureTheory
open scoped ENNReal

private def mixedCoordinates {d : ℕ} (k : ℕ) (x y : Fin d → ℝ) : Fin d → ℝ :=
  fun i => if (i : ℕ) < k then y i else x i

private theorem cellpair_preserving_coordinate_exchange {d : ℕ}
    (μ : Fin d → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (k : ℕ) :
    MeasurePreserving
      (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
        (mixedCoordinates k p.1 p.2, mixedCoordinates k p.2 p.1))
      ((Measure.pi μ).prod (Measure.pi μ)) ((Measure.pi μ).prod (Measure.pi μ)) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d)
  have he := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d) μ μ
  have hs : MeasurePreserving
      (fun w : Fin d → ℝ × ℝ => fun i : Fin d => if (i : ℕ) < k then (w i).swap else w i)
      (Measure.pi (fun i => (μ i).prod (μ i))) (Measure.pi (fun i => (μ i).prod (μ i))) := by
    refine measurePreserving_pi (fun i : Fin d => (μ i).prod (μ i))
      (fun i : Fin d => (μ i).prod (μ i))
      (f := fun i z => if (i : ℕ) < k then z.swap else z) (fun i => ?_)
    by_cases h : (i : ℕ) < k
    · simpa only [h, ite_true] using
        (Measure.measurePreserving_swap : MeasurePreserving Prod.swap ((μ i).prod (μ i)) ((μ i).prod (μ i)))
    · simp only [h, ite_false]
      exact MeasurePreserving.id ((μ i).prod (μ i))
  convert he.comp (hs.comp (he.symm e)) using 1
  funext p
  apply Prod.ext <;> funext i <;>
    by_cases h : (i : ℕ) < k <;> simp [e, mixedCoordinates, h, Function.comp_def,
      MeasurableEquiv.arrowProdEquivProdArrow]

private theorem mixedCoordinates_succ {d : ℕ} (i : Fin d) (x y : Fin d → ℝ) :
    mixedCoordinates ((i : ℕ) + 1) x y =
      Function.update (mixedCoordinates i x y) i (y i) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [mixedCoordinates]
  · rw [Function.update_of_ne h]
    unfold mixedCoordinates
    have hij : (j : ℕ) ≠ (i : ℕ) := fun he => h (Fin.ext he)
    have hlt : ((j : ℕ) < (i : ℕ) + 1) ↔ ((j : ℕ) < (i : ℕ)) := by omega
    simp only [hlt]

private theorem cellpair_linIntegral_coordinate_increment {d : ℕ}
    (μ : Fin d → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (i : Fin d)
    {f : (Fin d → ℝ) → ℝ} (hf : Measurable f) :
    (∫⁻ p, ENNReal.ofReal ((f (mixedCoordinates ((i : ℕ) + 1) p.1 p.2) -
        f (mixedCoordinates i p.1 p.2)) ^ 2) ∂((Measure.pi μ).prod (Measure.pi μ))) =
      ∫⁻ p, ENNReal.ofReal ((f (Function.update p.1 i p.2) - f p.1) ^ 2)
        ∂((Measure.pi μ).prod (μ i)) := by
  let π := Measure.pi μ
  let E (p : (Fin d → ℝ) × (Fin d → ℝ)) :=
    (mixedCoordinates i p.1 p.2, mixedCoordinates i p.2 p.1)
  let A (p : (Fin d → ℝ) × ℝ) :=
    ENNReal.ofReal ((f (Function.update p.1 i p.2) - f p.1) ^ 2)
  let B (p : (Fin d → ℝ) × (Fin d → ℝ)) := (p.1, p.2 i)
  have hB : MeasurePreserving B (π.prod π) (π.prod (μ i)) :=
    (MeasurePreserving.id π).prod (measurePreserving_eval μ i)
  have hA : Measurable A := by
    apply Measurable.ennreal_ofReal
    apply Measurable.pow_const
    refine (hf.comp ?_).sub (hf.comp measurable_fst)
    apply measurable_pi_iff.mpr
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [Function.update_self] using measurable_snd
    · simpa only [Function.update_of_ne hj, Function.comp_def] using (measurable_pi_apply j).comp measurable_fst
  calc
    _ = ∫⁻ p, A (B (E p)) ∂(π.prod π) := by
      apply lintegral_congr
      intro p
      simp only [A, B, E, mixedCoordinates_succ, mixedCoordinates, lt_irrefl, ite_false]
    _ = _ := ((hB.comp (cellpair_preserving_coordinate_exchange μ i)).lintegral_comp hA)

/-- The squared difference of two independent samples is controlled by the
sum of the squared differences from replacing each coordinate separately. -/
theorem cellpair_linIntegral_sq_difference_le_coordinate_sum {d : ℕ}
    (μ : Fin d → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] {f : (Fin d → ℝ) → ℝ}
    (hf : Measurable f) :
    (∫⁻ p, ENNReal.ofReal ((f p.2 - f p.1) ^ 2) ∂((Measure.pi μ).prod (Measure.pi μ))) ≤
      (d : ℝ≥0∞) * ∑ i : Fin d, ∫⁻ p,
        ENNReal.ofReal ((f (Function.update p.1 i p.2) - f p.1) ^ 2)
        ∂((Measure.pi μ).prod (μ i)) := by
  let π := Measure.pi μ
  let H (i : Fin d) (p : (Fin d → ℝ) × (Fin d → ℝ)) :=
    (f (mixedCoordinates ((i : ℕ) + 1) p.1 p.2) - f (mixedCoordinates i p.1 p.2)) ^ 2
  have hm (n : ℕ) : Measurable
      (fun p : (Fin d → ℝ) × (Fin d → ℝ) => mixedCoordinates n p.1 p.2) := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases h : (i : ℕ) < n
    · simpa only [mixedCoordinates, h, ite_true, Function.comp_def] using
        (measurable_pi_apply i).comp measurable_snd
    · simpa only [mixedCoordinates, h, ite_false, Function.comp_def] using
        (measurable_pi_apply i).comp measurable_fst
  have hH (i : Fin d) : Measurable (fun p => ENNReal.ofReal (H i p)) :=
    (((hf.comp (hm _)).sub (hf.comp (hm _))).pow_const 2).ennreal_ofReal
  calc
    _ ≤ ∫⁻ p, (d : ℝ≥0∞) * ∑ i : Fin d, ENNReal.ofReal (H i p) ∂(π.prod π) := by
      apply lintegral_mono
      intro p
      have hend : mixedCoordinates d p.1 p.2 = p.2 := by
        funext i
        simp [mixedCoordinates, i.isLt]
      have hinit : mixedCoordinates 0 p.1 p.2 = p.1 := by
        funext i
        simp [mixedCoordinates]
      have ht : f p.2 - f p.1 =
          ∑ i : Fin d, (f (mixedCoordinates ((i : ℕ) + 1) p.1 p.2) -
            f (mixedCoordinates i p.1 p.2)) := by
        let a (n : ℕ) := f (mixedCoordinates n p.1 p.2)
        calc
          _ = a d - a 0 := by simp only [a, hend, hinit]
          _ = ∑ n ∈ Finset.range d, (a (n + 1) - a n) :=
            (Finset.sum_range_sub a d).symm
          _ = _ := (Fin.sum_univ_eq_sum_range (fun n => a (n + 1) - a n) d).symm
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin d)))
        (f := fun i => f (mixedCoordinates ((i : ℕ) + 1) p.1 p.2) -
          f (mixedCoordinates i p.1 p.2)) (g := fun _ => (1 : ℝ))
      have hsq : (f p.2 - f p.1) ^ 2 ≤ (d : ℝ) * ∑ i : Fin d, H i p := by
        simp only [mul_one] at hcs
        rw [← ht] at hcs
        simpa [H, mul_comm] using hcs
      have hsum : ENNReal.ofReal (∑ i : Fin d, H i p) =
          ∑ i : Fin d, ENNReal.ofReal (H i p) :=
        ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _
      simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg d), hsum, ENNReal.ofReal_natCast] using
        ENNReal.ofReal_le_ofReal hsq
    _ = _ := by
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hH i),
        lintegral_finsetSum _ (fun i _ => hH i)]
      congr 1
      exact Finset.sum_congr rfl fun i _ => cellpair_linIntegral_coordinate_increment μ i hf

end SpontaneousStochasticity.Cellpair
