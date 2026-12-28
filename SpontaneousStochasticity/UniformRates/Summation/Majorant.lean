module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Real

/-! # Simultaneous bounds for a countable sum of finite layers -/

public section

namespace SpontaneousStochasticity.UniformRates.Summation

open MeasureTheory
open scoped ENNReal

variable {Ω F ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Summing the cell majorants on a finite layer preserves the common
event for all pairs of test functions. -/
theorem finite_majorant (Z : Finset ι) (I : ι → Ω → F → F → ℝ) (b : ℝ)
    (h : ∀ k ∈ Z, ∃ Y : Ω → ℝ≥0∞, Measurable Y ∧
      (∀ᵐ j ∂μ, ∀ f g, ENNReal.ofReal |I k j f g| ≤ Y j) ∧
      (∫⁻ j, Y j ∂μ) ≤ ENNReal.ofReal b) :
    ∃ Y : Ω → ℝ≥0∞, Measurable Y ∧
      (∀ᵐ j ∂μ, ∀ f g, ENNReal.ofReal |∑ k ∈ Z, I k j f g| ≤ Y j) ∧
      (∫⁻ j, Y j ∂μ) ≤ ENNReal.ofReal (Z.card * b) := by
  choose Y hm ha hb using fun k : Z => h k k.property
  refine ⟨fun j => ∑ k ∈ Z.attach, Y k j, Finset.measurable_sum _ (fun k _ => hm k), ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr ha] with j hj f g
    rw [← Real.enorm_eq_ofReal_abs, ← Finset.sum_attach Z]
    apply enorm_sum_le_of_le
    intro k _
    rw [Real.enorm_eq_ofReal_abs]
    exact hj k f g
  · rw [lintegral_finsetSum _ (fun k _ => hm k)]
    refine (Finset.sum_le_sum (fun k _ => hb k)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_attach, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]

/-- The expected supremum of a series is bounded by the sum of the
expected majorants. Only the majorants need to be measurable. -/
theorem lintegral_sup_le_of_hasSum (Z : ℕ → Finset ι) (I : ℕ → ι → Ω → F → F → ℝ)
    (J : Ω → F → F → ℝ) (b : ℕ → ℝ)
    (hs : ∀ j f g, HasSum (fun i => ∑ k ∈ Z i, I i k j f g) (J j f g))
    (h : ∀ i, ∀ k ∈ Z i, ∃ Y : Ω → ℝ≥0∞, Measurable Y ∧
      (∀ᵐ j ∂μ, ∀ f g, ENNReal.ofReal |I i k j f g| ≤ Y j) ∧
      (∫⁻ j, Y j ∂μ) ≤ ENNReal.ofReal (b i)) :
    (∫⁻ j, ⨆ f, ⨆ g, ENNReal.ofReal |J j f g| ∂μ) ≤
      ∑' i, ENNReal.ofReal ((Z i).card * b i) := by
  choose Y hm ha hb using fun i => finite_majorant (Z i) (I i) (b i) (h i)
  refine (lintegral_mono_ae (g := fun j => ∑' i, Y i j) ?_).trans ?_
  · filter_upwards [ae_all_iff.mpr ha] with j hj
    refine iSup_le fun f => iSup_le fun g => ?_
    rw [← Real.enorm_eq_ofReal_abs]
    apply (hs j f g).enorm_le_of_bounded ENNReal.summable.hasSum
    intro i
    rw [Real.enorm_eq_ofReal_abs]
    exact hj i f g
  · rw [lintegral_tsum (fun i => (hm i).aemeasurable)]
    exact ENNReal.tsum_le_tsum hb

end SpontaneousStochasticity.UniformRates.Summation
