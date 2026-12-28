module

public import SpontaneousStochasticity.Grad.Realization
public import Homogenization.CoarseGraining.Definitions
import Mathlib.MeasureTheory.Integral.Prod

/-! # Expected weighted spatial averages of stationary realizations -/

public section

namespace SpontaneousStochasticity.Dirmean

open Grad Homogenization MeasureTheory

/-- The expected weighted spatial average of a stationary observable is
its mean times the average weight on the spatial window. -/
theorem dirichlet_stationary_weighted_average {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (U : Set (Vec d)) [IsFiniteMeasure (volumeMeasureOn U)]
    {f : ShellSequence d → ℝ} (hf : Measurable f) (hi : Integrable f P.toMeasure)
    {ψ : Vec d → ℝ} (hψ : Measurable ψ) {B : ℝ} (hb : ∀ x, ‖ψ x‖ ≤ B) :
    Integrable (fun ω => volumeAverage U (fun x => ψ x * shellRealization f ω x)) P.toMeasure ∧
      (∫ ω, volumeAverage U (fun x => ψ x * shellRealization f ω x) ∂P.toMeasure) =
        volumeAverage U ψ * ∫ ω, f ω ∂P.toMeasure := by
  let η := volumeMeasureOn U
  have hr : Integrable (Function.uncurry (shellRealization f)) (P.toMeasure.prod η) :=
    memLp_one_iff_integrable.mp
      (memLp_shellRealization (memLp_one_iff_integrable.mpr hi) hP η)
  let g : ShellSequence d × Vec d → ℝ := fun p => ψ p.2 * shellRealization f p.1 p.2
  have hg : Integrable g (P.toMeasure.prod η) :=
    hr.bdd_mul (hψ.comp measurable_snd).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hb p.2)
  have he (x : Vec d) : (∫ ω, g (ω, x) ∂P.toMeasure) =
      ψ x * ∫ ω, f ω ∂P.toMeasure := by
    change (∫ ω, ψ x * f (Algsuperdiff.Frozen.Assumptions.ShellField.translateSequence x ω)
      ∂P.toMeasure) = _
    rw [integral_const_mul]
    congr 1
    have ht := Ergodic.shellLaw_measurePreserving_translate hP x
    exact (integral_map ht.measurable.aemeasurable
      (ht.map_eq.symm ▸ hf.stronglyMeasurable.aestronglyMeasurable)).symm.trans
        (congrArg (fun μ => ∫ ω, f ω ∂μ) ht.map_eq)
  refine ⟨hg.integral_prod_left.const_mul _, ?_⟩
  change (∫ ω, (volume U).toReal⁻¹ * (∫ x, g (ω, x) ∂η) ∂P.toMeasure) =
    ((volume U).toReal⁻¹ * ∫ x, ψ x ∂η) * ∫ ω, f ω ∂P.toMeasure
  rw [integral_const_mul, ← integral_prod g hg, integral_prod_symm g hg]
  simp_rw [he]
  rw [integral_mul_const, mul_assoc]

end SpontaneousStochasticity.Dirmean
