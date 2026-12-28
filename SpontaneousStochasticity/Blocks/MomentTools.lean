module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Homogenization.Probability.IndependentSums.GammaSigma.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Measurable suprema and Gaussian moment bounds -/

public section

namespace SpontaneousStochasticity.Blocks

open Filter Homogenization.IndependentSums MeasureTheory
open scoped ENNReal Topology

/-- A bounded supremum of continuous functions in the spatial variable is
measurable from evaluations on a countable dense sequence. -/
theorem measurable_ciSup_of_continuous {Ω X : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace X] [SecondCountableTopology X] [Nonempty X]
    {F : Ω → X → ℝ} (hcont : ∀ ω, Continuous (F ω))
    (hbounded : ∀ ω, BddAbove (Set.range (F ω)))
    (hmeas : ∀ x, Measurable (fun ω => F ω x)) :
    Measurable (fun ω => ⨆ x, F ω x) := by
  obtain ⟨δ, hδ⟩ := TopologicalSpace.exists_dense_seq X
  have heq (ω : Ω) : (⨆ x, F ω x) = ⨆ n, F ω (δ n) := by
    have hB : BddAbove (Set.range fun n => F ω (δ n)) :=
      (hbounded ω).mono (by rintro _ ⟨n, rfl⟩; exact ⟨δ n, rfl⟩)
    refine le_antisymm (ciSup_le fun x => ?_) (ciSup_le fun n => le_ciSup (hbounded ω) (δ n))
    obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.1 (hδ x)
    refine le_of_tendsto ((hcont ω).continuousAt.tendsto.comp ht) (Eventually.of_forall fun n => ?_)
    obtain ⟨i, hi⟩ := hv n
    change F ω (v n) ≤ _
    rw [← hi]
    exact le_ciSup hB i
  simp_rw [heq]
  exact Measurable.iSup fun n => hmeas (δ n)

/-- A one-sided Gaussian tail gives all positive moments of order at least one
for a nonnegative measurable variable. -/
theorem eLpNorm_le_of_gammaTwo {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    (hX0 : ∀ ω, 0 ≤ X ω) {A p : ℝ} (hA : 0 < A) (hp : 1 ≤ p)
    (hTail : IsBigOWith μ (gammaSigma 2) X A) :
    eLpNorm X (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (gammaMomentConst 2 * Real.sqrt p * A) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hM := lintegral_rpow_le_of_isBigOWith_gammaSigma (by norm_num : (0 : ℝ) < 2)
    hA hp hX0 hX.aemeasurable hTail
  have htwo : p ^ (2 : ℝ)⁻¹ = Real.sqrt p := by
    rw [Real.sqrt_eq_rpow]
    norm_num
  have henorm (ω : Ω) : ‖X ω‖ₑ ^ p = ENNReal.ofReal (X ω ^ p) := by
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hX0 ω),
      ENNReal.ofReal_rpow_of_nonneg (hX0 ω) hp0.le]
  have hpos : 0 ≤ gammaMomentConst 2 * Real.sqrt p * A :=
    mul_nonneg (mul_nonneg (gammaMomentConst_pos (by norm_num)).le (Real.sqrt_nonneg _)) hA.le
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp0)
    ENNReal.ofReal_ne_top hX.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le, one_div,
    ENNReal.rpow_inv_le_iff hp0]
  simp_rw [henorm]
  rw [ENNReal.ofReal_rpow_of_nonneg hpos hp0.le, ← htwo]
  exact hM

end SpontaneousStochasticity.Blocks
