module

public import SpontaneousStochasticity.Cellprob.CostMoment
public import SpontaneousStochasticity.Cellprob.Factors
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import SpontaneousStochasticity.Cellprob.CoefficientMeasurable
public import SpontaneousStochasticity.CoarseObservables.CubeCoefficients
public import SpontaneousStochasticity.CoarseObservables.UniformAggregates
public import Homogenization.Book.Ch02.Theorems.HomogenizationError.ResponseBounds
public import SpontaneousStochasticity.CoarseObservables.DefectContinuity
public import Homogenization.Geometry.Translation
public import SpontaneousStochasticity.Cellprob.CutoffMoment
public import Algsuperdiff.Section3.Observable.Comparator
public import Algsuperdiff.Section4.Support.FluxCorrectedRepresentative
public import Homogenization.Ambient.HilbertFinite
public import Homogenization.Book.Ch02.MultiscaleEllipticity
public import Homogenization.Book.Ch02.HomogenizationError
public import Homogenization.Ambient.ScalarMatrix

import SpontaneousStochasticity.Cellprob.Factors
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Order.LiminfLimsup
import SpontaneousStochasticity.Cellprob.FactorMeasurable
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli

/-! # A single measurable event for the cell factors -/

public section

namespace SpontaneousStochasticity.Cellprob

open Homogenization Homogenization.Book.Ch02 MeasureTheory Filter
open scoped ENNReal

private theorem measurable_goodDyadicFactors {X : Type*} [MeasurableSpace X]
    (K : ℕ → X → ℝ≥0∞) (C : ℚ → ℕ → X → ℝ≥0∞)
    (hK : ∀ i, Measurable (K i)) (hC : ∀ q i, Measurable (C q i)) :
    Measurable (fun j => (∀ i, K i j < ⊤) ∧ liminf (fun i => K i j) atTop < ⊤ ∧
      (⨆ i : ℕ, K i j / (1 + (i : ℝ≥0∞)) ^ (2 : ℕ)) < ⊤ ∧
      (∀ q : ℚ, 0 < q → liminf (fun i => C q i j) atTop < ⊤)) := by
  have hf : Measurable (fun j => ∀ i, K i j < ⊤) :=
    Measurable.forall fun i => measurableSet_setOfPred.1 (measurableSet_lt (hK i) measurable_const)
  have hl : Measurable (fun j => liminf (fun i => K i j) atTop < ⊤) :=
    measurableSet_setOfPred.1 (measurableSet_lt (Measurable.liminf hK) measurable_const)
  have hs : Measurable (fun j => (⨆ i : ℕ, K i j / (1 + (i : ℝ≥0∞)) ^ (2 : ℕ)) < ⊤) :=
    measurableSet_setOfPred.1 (measurableSet_lt
      (Measurable.iSup fun i => (hK i).div measurable_const) measurable_const)
  have hq : Measurable (fun j => ∀ q : ℚ, 0 < q → liminf (fun i => C q i j) atTop < ⊤) :=
    Measurable.forall fun q => measurable_const.imp
      (measurableSet_setOfPred.1 (measurableSet_lt (Measurable.liminf (hC q)) measurable_const))
  exact hf.and (hl.and (hs.and hq))

/-- A finite liminf gives one increasing sequence of indices on which the
whole factor is bounded. -/
theorem cellprob_bounded_dyadic_subsequence {K : ℕ → ℝ≥0∞}
    (hK : liminf K atTop < ⊤) :
    ∃ (B : ℝ≥0∞) (u : ℕ → ℕ), B < ⊤ ∧ StrictMono u ∧ ∀ n, K (u n) ≤ B := by
  obtain ⟨B, hB, hBtop⟩ := exists_between hK
  have hfreq : ∃ᶠ i in atTop, K i < B :=
    frequently_lt_of_liminf_lt (isCoboundedUnder_ge_of_le (x := ⊤) _ (fun _ => le_top)) hB
  obtain ⟨u, hu, hb⟩ := extraction_of_frequently_atTop hfreq
  exact ⟨B, u, hBtop, hu, fun n => (hb n).le⟩

end SpontaneousStochasticity.Cellprob
