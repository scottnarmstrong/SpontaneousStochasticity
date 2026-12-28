module

public import SpontaneousStochasticity.Gauss.Parameters
public import Algsuperdiff.Section5.Support.AuxiliaryScale
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # The common fixed-viscosity comparison event -/

public section

namespace SpontaneousStochasticity.Gauss

open Algsuperdiff.Section5.Support Homogenization MeasureTheory Set
open scoped ENNReal NNReal

/-- The good event for the Gaussian comparison. The set `full`
is the intersection of the full-measure events for the separate estimates. -/
@[expose] noncomputable def gaussianComparisonEvent {d : ℕ} (gamma cstar : ℝ)
    (t : ℝ≥0) (m : ℤ) (nu : ℝ)
    (full : Set (ShellSequence d)) (E : ShellSequence d → ℝ)
    (SL : ShellSequence d → ℝ≥0∞)
    (SS : gaussianWindowGrid d gamma m → ShellSequence d → ℝ≥0∞) :
    Set (ShellSequence d) :=
  full ∩ {j | E j ≤ Real.rpow gamma (1 / 3)} ∩
    {j | SL j ≤ ENNReal.ofReal
      (displacementMinScale nu cstar gamma (2 * (t : ℝ)) (m + gaussianCubeEnlargement gamma))} ∩
    ⋂ z, {j | SS z j ≤ ENNReal.ofReal
      (displacementMinScale nu cstar gamma (2 * gaussianWindow gamma * (t : ℝ))
        (gaussianWindowScale gamma m))}

variable {d : ℕ} (gamma cstar : ℝ) (t : ℝ≥0) (m : ℤ) (nu : ℝ)
  (full : Set (ShellSequence d)) (E : ShellSequence d → ℝ)
  (SL : ShellSequence d → ℝ≥0∞)
  (SS : gaussianWindowGrid d gamma m → ShellSequence d → ℝ≥0∞)

theorem gaussianComparisonEvent_measurable [Countable (gaussianWindowGrid d gamma m)]
    (hfull : MeasurableSet full) (hE : Measurable E)
    (hSL : Measurable SL) (hSS : ∀ z, Measurable (SS z)) :
    MeasurableSet (gaussianComparisonEvent gamma cstar t m nu full E SL SS) :=
  ((hfull.inter (measurableSet_le hE measurable_const)).inter
    (measurableSet_le hSL measurable_const)).inter
      (MeasurableSet.iInter fun z => measurableSet_le (hSS z) measurable_const)

theorem gaussianComparisonEvent_compl_le [Fintype (gaussianWindowGrid d gamma m)]
    (P : ProbabilityMeasure (ShellSequence d))
    (hfull : MeasurableSet full) (hfull' : P.toMeasure full = 1) :
    P.toMeasure (gaussianComparisonEvent gamma cstar t m nu full E SL SS)ᶜ ≤
      P.toMeasure {j | Real.rpow gamma (1 / 3) < E j} +
      P.toMeasure {j | ENNReal.ofReal
        (displacementMinScale nu cstar gamma (2 * (t : ℝ)) (m + gaussianCubeEnlargement gamma)) <
          SL j} +
      ∑ z, P.toMeasure {j | ENNReal.ofReal
        (displacementMinScale nu cstar gamma (2 * gaussianWindow gamma * (t : ℝ))
          (gaussianWindowScale gamma m)) < SS z j} := by
  let G := {j | Real.rpow gamma (1 / 3) < E j}
  let T := {j | ENNReal.ofReal
    (displacementMinScale nu cstar gamma (2 * (t : ℝ)) (m + gaussianCubeEnlargement gamma)) <
      SL j}
  let U z := {j | ENNReal.ofReal
    (displacementMinScale nu cstar gamma (2 * gaussianWindow gamma * (t : ℝ))
      (gaussianWindowScale gamma m)) < SS z j}
  have heq : (gaussianComparisonEvent gamma cstar t m nu full E SL SS)ᶜ =
      fullᶜ ∪ G ∪ T ∪ ⋃ z, U z := by
    ext x
    simp only [gaussianComparisonEvent, mem_compl_iff, mem_inter_iff, mem_ofPred_eq,
      mem_iInter, not_and_or, not_le, not_forall, mem_union, mem_iUnion, G, T, U]
  rw [heq]
  have hzero : P.toMeasure fullᶜ = 0 := by
    rw [prob_compl_eq_one_sub hfull, hfull', tsub_self]
  calc
    _ ≤ P.toMeasure (fullᶜ ∪ G ∪ T) + P.toMeasure (⋃ z, U z) := measure_union_le _ _
    _ ≤ (P.toMeasure (fullᶜ ∪ G) + P.toMeasure T) + ∑ z, P.toMeasure (U z) :=
      add_le_add (measure_union_le _ _) (measure_iUnion_fintype_le _ _)
    _ ≤ (P.toMeasure fullᶜ + P.toMeasure G) + P.toMeasure T + ∑ z, P.toMeasure (U z) :=
      add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl
    _ = _ := by rw [hzero, zero_add]

/-- Markov's inequality at an arbitrary positive moment order, expressed
in terms of the moment root used in the homogenization estimate. -/
theorem gaussian_measure_error_gt {Ω : Type*} [MeasurableSpace Ω] (mu : Measure Ω)
    {E : Ω → ℝ} (hE : Measurable E) {u p b : ℝ}
    (hu : 0 < u) (hp : 0 < p) (hb : 0 ≤ b)
    (hmom : (∫⁻ j, ENNReal.ofReal (E j) ^ p ∂mu) ^ p⁻¹ ≤ ENNReal.ofReal b) :
    mu {j | u < E j} ≤ ENNReal.ofReal ((b / u) ^ p) := by
  let f (j : Ω) := ENNReal.ofReal (E j) ^ p
  let a := ENNReal.ofReal u ^ p
  have ha : 0 < a := ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hu) ENNReal.ofReal_ne_top
  have haTop : a ≠ ⊤ := by
    dsimp only [a]
    rw [ENNReal.ofReal_rpow_of_nonneg hu.le hp.le]
    exact ENNReal.ofReal_ne_top
  have hMeas : Measurable f := (ENNReal.measurable_ofReal.comp hE).pow_const _
  have hsub : {j | u < E j} ⊆ {j | a ≤ f j} := fun _ hj =>
    ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (le_of_lt hj)) hp.le
  have hm : (∫⁻ j, f j ∂mu) ≤ ENNReal.ofReal b ^ p := (ENNReal.rpow_inv_le_iff hp).1 hmom
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div hMeas.aemeasurable ha.ne' haTop).trans ?_)
  calc
    _ ≤ ENNReal.ofReal b ^ p / a := ENNReal.div_le_div_right hm _
    _ = _ := by
      dsimp only [a]
      rw [← ENNReal.div_rpow_of_nonneg _ _ hp.le, ← ENNReal.ofReal_div_of_pos hu,
        ENNReal.ofReal_rpow_of_nonneg (div_nonneg hb hu.le) hp.le]

end SpontaneousStochasticity.Gauss
