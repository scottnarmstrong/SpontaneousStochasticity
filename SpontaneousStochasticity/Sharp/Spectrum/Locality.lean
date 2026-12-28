module

public import SpontaneousStochasticity.Sharp.Spectrum.Measurability
import Algsuperdiff.Section3.Provider.BadEvents.LocalMeasurability
import Algsuperdiff.Probability.IndependenceMap
import Mathlib.Probability.Independence.Integration
import SpontaneousStochasticity.Shell.SampleSpace

/-! # Finite-range covariances of values and derivatives -/

public section

namespace SpontaneousStochasticity.Sharp.Spectrum

open Homogenization Homogenization.Book.Ch02 MeasureTheory ProbabilityTheory
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Provider.BadEvents
open scoped Matrix.Norms.Elementwise

noncomputable section

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem integral_eq_zero_of_odd (hP : ShellLaw d γ cstar P)
    {f : ShellSequence d → ℝ} (hf : Measurable f)
    (ho : ∀ j, f (ShellField.negateSequence j) = -f j) :
    (∫ j, f j ∂P.toMeasure) = 0 := by
  have hm := Shell.measurePreserving_negate hP
  have he : (∫ j, f (ShellField.negateSequence j) ∂P.toMeasure) =
      ∫ j, f j ∂P.toMeasure := by
    rw [← integral_map hm.measurable.aemeasurable hf.stronglyMeasurable.aestronglyMeasurable,
      hm.map_eq]
  simp_rw [ho] at he
  rw [integral_neg] at he
  linarith

/-- Every drift component has mean zero by the sign symmetry of the shell law. -/
theorem integral_drift_eq_zero (hP : ShellLaw d γ cstar P) (x : Vec d) (i : Fin d) :
    (∫ j, drift j x i ∂P.toMeasure) = 0 := by
  apply integral_eq_zero_of_odd hP (measurable_drift_fixed x i)
  intro j
  simp only [drift, ShellField.negateSequence_apply, ShellField.negate_deriv,
    neg_apply, Matrix.neg_apply, Finset.sum_neg_distrib]

/-- Every matrix entry of the shell has mean zero. -/
theorem integral_entry_eq_zero (hP : ShellLaw d γ cstar P) (x : Vec d) (a i : Fin d) :
    (∫ j, j 0 x a i ∂P.toMeasure) = 0 := by
  apply integral_eq_zero_of_odd hP (f := fun j => j 0 x a i)
    ((ShellField.measurable_eval_entry x a i).comp ShellField.measurable_zeroShellMap)
  intro j
  exact congrArg (fun A : Mat d => A a i) (ShellField.negate_apply (j 0) x)

private theorem local_indep (hP : ShellLaw d γ cstar P)
    {U V : Set (Vec d)} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hsep : ∀ x ∈ U, ∀ y ∈ V, Real.sqrt d ≤ vecNorm (x-y))
    {f g : ShellField d → ℝ}
    (hf : @Measurable _ _ (ShellField.lihLocalSigma U) _ f)
    (hg : @Measurable _ _ (ShellField.lihLocalSigma V) _ g) :
    IndepFun (fun j : ShellSequence d => f (j 0)) (fun j => g (j 0)) P.toMeasure := by
  obtain ⟨_, hJ1, _, _, _, _⟩ := hP
  have h := hJ1.range_dependence U V hU hV (fun _ _ hx hy => hsep _ hx _ hy)
  have hc : Indep ((ShellField.lihLocalSigma U).comap (fun j : ShellSequence d => j 0))
      ((ShellField.lihLocalSigma V).comap (fun j : ShellSequence d => j 0)) P.toMeasure :=
    (Algsuperdiff.Probability.indep_comap_iff_indep_map
      ShellField.measurable_zeroShellMap.aemeasurable
      (ShellField.lihLocalSigma_le_borel U) (ShellField.lihLocalSigma_le_borel V)).mpr (by
        simpa only [ShellField.zeroShellLaw, ProbabilityMeasure.toMeasure_map,
          ShellField.measurable_zeroShellMap.aemeasurable] using h)
  exact indep_of_indep_of_le hc (hf.comp (comap_measurable _)).comap_le
    (hg.comp (comap_measurable _)).comap_le

private theorem separated_balls {x y : Vec d} (h : Real.sqrt d < dist x y) :
    ∃ r : ℝ, 0 < r ∧ ∀ u ∈ Metric.closedBall x r, ∀ v ∈ Metric.closedBall y r,
      Real.sqrt d ≤ vecNorm (u-v) := by
  let r := (dist x y - Real.sqrt d) / 3
  have hr : 0 < r := by dsimp [r]; linarith
  refine ⟨r, hr, ?_⟩
  intro u hu v hv
  have hh := dist_triangle4 x u v y
  have hu' := Metric.mem_closedBall.mp hu
  have hv' := Metric.mem_closedBall.mp hv
  rw [dist_comm u x] at hu'
  have hnorm := ShellField.norm_vec_le_vecNorm (u-v)
  have hnorm' : dist u v ≤ vecNorm (u-v) := by
    rwa [dist_eq_norm]
  dsimp [r] at hu' hv'
  linarith

/-- Matrix values at sufficiently separated points are uncorrelated. -/
theorem integral_entry_mul_eq_zero (hP : ShellLaw d γ cstar P)
    {x y : Vec d} (h : Real.sqrt d < dist x y) (a i b l : Fin d) :
    (∫ j, j 0 x a i * j 0 y b l ∂P.toMeasure) = 0 := by
  obtain ⟨r, hr, hsep⟩ := separated_balls h
  have hi := local_indep hP Metric.isClosed_closedBall.measurableSet
    Metric.isClosed_closedBall.measurableSet hsep
    (measurable_entry_eval_lihLocalSigma hr (Set.Subset.rfl) a i)
    (measurable_entry_eval_lihLocalSigma hr (Set.Subset.rfl) b l)
  rw [hi.integral_fun_mul_eq_mul_integral
    (((ShellField.measurable_eval_entry x a i).comp ShellField.measurable_zeroShellMap).aestronglyMeasurable)
    (((ShellField.measurable_eval_entry y b l).comp ShellField.measurable_zeroShellMap).aestronglyMeasurable),
    integral_entry_eq_zero hP, zero_mul]

private theorem measurable_drift_local {U : Set (Vec d)} {x : Vec d} {r : ℝ}
    (hr : 0 < r) (hU : Metric.closedBall x r ⊆ U) (i : Fin d) :
    @Measurable _ _ (ShellField.lihLocalSigma U) _
      (fun a : ShellField d => ∑ k : Fin d, a.deriv x (basisVec k) k i) := by
  apply Finset.measurable_sum
  intro k _
  exact measurable_entry_eval_deriv_lihLocalSigma hr hU (basisVec k) k i

/-- Drift components at sufficiently separated points are uncorrelated. -/
theorem integral_drift_mul_eq_zero (hP : ShellLaw d γ cstar P)
    {x y : Vec d} (h : Real.sqrt d < dist x y) (i l : Fin d) :
    (∫ j, drift j x i * drift j y l ∂P.toMeasure) = 0 := by
  obtain ⟨r, hr, hsep⟩ := separated_balls h
  have hi := local_indep hP Metric.isClosed_closedBall.measurableSet
    Metric.isClosed_closedBall.measurableSet hsep
    (measurable_drift_local hr Set.Subset.rfl i) (measurable_drift_local hr Set.Subset.rfl l)
  change IndepFun (fun j => drift j x i) (fun j => drift j y l) P.toMeasure at hi
  rw [hi.integral_fun_mul_eq_mul_integral
    (measurable_drift_fixed x i).aestronglyMeasurable
    (measurable_drift_fixed y l).aestronglyMeasurable,
    integral_drift_eq_zero hP, zero_mul]

end
end SpontaneousStochasticity.Sharp.Spectrum
