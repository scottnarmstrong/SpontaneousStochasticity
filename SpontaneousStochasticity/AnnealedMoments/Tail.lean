module

public import SpontaneousStochasticity.Statements.Defs.InviscidSpreadingLength
public import Algsuperdiff.Section5.Support.IntrinsicScale
public import Algsuperdiff.Section5.Support.AuxiliaryScale
public import SpontaneousStochasticity.Statements.Defs.AnnealedPathLaw
public import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
public import SpontaneousStochasticity.Gauge.Cutoff
public import Homogenization.Ambient.Euclidean
import SpontaneousStochasticity.Threshold.Tails
import SpontaneousStochasticity.Threshold.Moments
import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
import SpontaneousStochasticity.Gauge.Cutoff
import Algsuperdiff.Section5.Support.AuxiliaryScale
import SpontaneousStochasticity.Threshold.Admissibility
import SpontaneousStochasticity.Goodexit.Admissible
import SpontaneousStochasticity.Goodexit.Scales
import SpontaneousStochasticity.Statements.Defs.ShellLaw
import Algsuperdiff.Section5.Support.DisplacementScale
import SpontaneousStochasticity.Goodexit.ExitAtScale
import SpontaneousStochasticity.Goodexit.FiniteCube
import SpontaneousStochasticity.Goodexit.OneCube
import SpontaneousStochasticity.Goodexit.ExitProbability
import SpontaneousStochasticity.Goodexit.GoodCubeTorsion
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import MarkovProcess.Path.ExitTime

/-! # Averaging the centered exit tail over the shell law -/

public section

namespace SpontaneousStochasticity.AnnealedMoments

open Homogenization MarkovProcess MeasureTheory Set
open Algsuperdiff.Section5.Support
open scoped ENNReal NNReal

theorem continuous_annealed_displacement {d : ℕ} (t : NNReal) :
    Continuous (fun w : ContinuousPath (Vec d) => euclideanNorm (w t)) := by
  have h : Continuous (euclideanNorm (d := d)) := by
    unfold euclideanNorm vecNormSq vecDot
    exact Real.continuous_sqrt.comp
      (continuous_finsetSum _ (fun i _ => (continuous_apply i).mul (continuous_apply i)))
  exact h.comp (ContinuousPath.continuous_eval t)

private theorem measurable_annealed_pathLaw_toMeasure {d : ℕ} {A : Set (ShellSequence d)}
    {L : A → Vec d → PathLaw d}
    (hL : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L)) :
    Measurable (fun j => (L j 0).toMeasure) := by
  let : ∀ j, IsProbabilityMeasure (L j 0).toMeasure := fun j => (L j 0).2
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (BorelSpace.measurable_eq (α := ContinuousPath (Vec d))) isPiSystem_isOpen ?_
  intro U hU
  have hEval : @Measurable _ _ (borel (PathLaw d)) inferInstance
      (fun mu : PathLaw d => mu.toMeasure U) := by
    let : MeasurableSpace (PathLaw d) := borel (PathLaw d)
    let : BorelSpace (PathLaw d) := ⟨rfl⟩
    apply LowerSemicontinuous.measurable
    apply lowerSemicontinuous_iff_le_liminf.mpr
    intro mu
    exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto
      (show Filter.Tendsto id (nhds mu) (nhds mu) from Filter.tendsto_id) hU
  exact hEval.comp (hL.comp (measurable_id.prodMk measurable_const))

/-- Integration under the annealed law is iterated integration over shells
and paths. -/
theorem lintegral_annealedPathLaw {d : ℕ}
    (P : ProbabilityMeasure (ShellSequence d)) {A : Set (ShellSequence d)}
    (hA : MeasurableSet A) (hfull : P.toMeasure A = 1)
    {L : A → Vec d → PathLaw d}
    (hL : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L))
    {f : ContinuousPath (Vec d) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w, f w ∂(annealedPathLaw P hA hfull L hL).toMeasure) =
      ∫⁻ j : A, (∫⁻ w, f w ∂(L j 0).toMeasure) ∂(P.toMeasure.comap ((↑) : A → ShellSequence d)) := by
  change (∫⁻ w, f w ∂((P.toMeasure.comap ((↑) : A → ShellSequence d)).bind
    (fun j => (L j 0).toMeasure))) = _
  exact Measure.lintegral_bind (measurable_annealed_pathLaw_toMeasure hL).aemeasurable hf.aemeasurable

private theorem measure_annealedPathLaw_le_of_exception {d : ℕ}
    (P : ProbabilityMeasure (ShellSequence d)) {A B : Set (ShellSequence d)}
    (hA : MeasurableSet A) (hfull : P.toMeasure A = 1) (hB : MeasurableSet B)
    {L : A → Vec d → PathLaw d}
    (hL : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L))
    {E : Set (ContinuousPath (Vec d))} (hE : MeasurableSet E) {q : ℝ≥0∞}
    (h : ∀ᵐ j : A ∂(P.toMeasure.comap ((↑) : A → ShellSequence d)),
      (j : ShellSequence d) ∉ B → (L j 0).toMeasure E ≤ q) :
    (annealedPathLaw P hA hfull L hL).toMeasure E ≤ P.toMeasure B + q := by
  let μ := P.toMeasure.comap ((↑) : A → ShellSequence d)
  let B' : Set A := ((↑) : A → ShellSequence d) ⁻¹' B
  have hB' : MeasurableSet B' := measurable_subtype_coe hB
  have hprob : μ univ = 1 := by
    dsimp only [μ]
    rw [(MeasurableEmbedding.subtype_coe hA).comap_apply, image_univ, Subtype.range_coe, hfull]
  change ((μ.bind fun j => (L j 0).toMeasure) E) ≤ _
  rw [Measure.bind_apply hE (measurable_annealed_pathLaw_toMeasure hL).aemeasurable]
  calc
    _ ≤ ∫⁻ j : A, B'.indicator 1 j + q ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [h] with j hj
      by_cases hjB : j ∈ B'
      · rw [indicator_of_mem hjB]
        exact ((measure_mono (subset_univ E)).trans_eq (measure_univ)).trans (le_self_add)
      · rw [indicator_of_notMem hjB, zero_add]
        exact hj hjB
    _ = μ B' + q := by
      have hI : Measurable (B'.indicator (1 : A → ℝ≥0∞)) := measurable_const.indicator hB'
      rw [lintegral_add_left hI, lintegral_indicator_one hB', lintegral_const, hprob, mul_one]
    _ ≤ _ := by
      dsimp only [μ]
      rw [(MeasurableEmbedding.subtype_coe hA).comap_apply]
      have hmono : P.toMeasure (((↑) : A → ShellSequence d) '' B') ≤ P.toMeasure B :=
        measure_mono (image_preimage_subset _ _)
      exact add_le_add_left hmono _

private theorem sq_norm_le_of_mem_centered_openCube {d : ℕ} {x : Vec d} {r : ℝ}
    (hr : 0 ≤ r) (hx : x ∈ openCube 0 r) : (euclideanNorm x) ^ (2 : ℕ) ≤ (d : ℝ) * r ^ (2 : ℕ) := by
  rw [euclideanNorm_sq, vecNormSq, vecDot]
  calc
    _ ≤ ∑ _ : Fin d, r ^ (2 : ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      have hi := hx i (mem_univ i)
      change (0 : ℝ) - r / 2 < x i ∧ x i < 0 + r / 2 at hi
      have habs : |x i| ≤ r := abs_le.mpr ⟨by linarith only [hi.1, hr], by linarith only [hi.2, hr]⟩
      rw [← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = _ := by simp

end SpontaneousStochasticity.AnnealedMoments
