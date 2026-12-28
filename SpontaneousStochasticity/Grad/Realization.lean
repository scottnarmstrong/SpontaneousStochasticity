module

public import SpontaneousStochasticity.Ergodic.ShellStationarity
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import SpontaneousStochasticity.Shell.SampleSpace
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.MeasureTheory.Function.L2Space

/-! # Realizations of stationary observables

The law of a realization sampled over a spatial window is the shell law
multiplied by the volume of the window. This also transfers equality of
probability-space representatives to almost every local realization.
-/

public section

namespace SpontaneousStochasticity.Grad

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory
open scoped ENNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
variable {E : Type*}

/-- The spatial realization of a sample observable under the canonical shifts. -/
@[expose] noncomputable def shellRealization (f : ShellSequence d → E) (ω : ShellSequence d) (x : Vec d) : E :=
  f (ShellField.translateSequence x ω)

theorem measurable_shellRealization [MeasurableSpace E]
    {f : ShellSequence d → E} (hf : Measurable f) :
    Measurable (Function.uncurry (shellRealization f)) :=
  hf.comp Shell.measurable_translate_joint

/-- Every spatial section of the sample shift preserves the law, so its
pushforward from a product measure integrates a constant marginal. -/
theorem map_shell_shift_prod (hP : ShellLaw d gamma cstar P) (η : Measure (Vec d))
    [SFinite η] :
    Measure.map (Function.uncurry (shellRealization (id : ShellSequence d → _)))
      (P.toMeasure.prod η) = η Set.univ • P.toMeasure := by
  ext s hs
  rw [Measure.map_apply (measurable_shellRealization measurable_id) hs,
    Measure.prod_apply_symm ((measurable_shellRealization measurable_id) hs)]
  have he (x : Vec d) :
      P.toMeasure ((fun ω : ShellSequence d => (ω, x)) ⁻¹'
        (Function.uncurry (shellRealization id) ⁻¹' s)) = P.toMeasure s :=
    (Ergodic.shellLaw_measurePreserving_translate hP x).measure_preimage hs.nullMeasurableSet
  simp_rw [he]
  rw [lintegral_const, Measure.smul_apply, smul_eq_mul, mul_comm]

theorem ae_shellRealization_congr {f g : ShellSequence d → E}
    (hP : ShellLaw d gamma cstar P) (η : Measure (Vec d)) [SFinite η]
    (he : f =ᵐ[P.toMeasure] g) :
    Function.uncurry (shellRealization f) =ᵐ[P.toMeasure.prod η]
      Function.uncurry (shellRealization g) := by
  let T := Function.uncurry (shellRealization (id : ShellSequence d → _))
  have hT : Measure.QuasiMeasurePreserving T (P.toMeasure.prod η) P.toMeasure := by
    refine ⟨measurable_shellRealization measurable_id, ?_⟩
    rw [map_shell_shift_prod hP η]
    exact Measure.smul_absolutelyContinuous
  exact hT.ae_eq_comp he

theorem memLp_shellRealization [NormedAddCommGroup E] {p : ℝ≥0∞}
    {f : ShellSequence d → E} (hf : MemLp f p P.toMeasure)
    (hP : ShellLaw d gamma cstar P) (η : Measure (Vec d)) [IsFiniteMeasure η] :
    MemLp (Function.uncurry (shellRealization f)) p (P.toMeasure.prod η) := by
  let T := Function.uncurry (shellRealization (id : ShellSequence d → _))
  have hT : Measurable T := measurable_shellRealization measurable_id
  have hm : MemLp f p (Measure.map T (P.toMeasure.prod η)) := by
    rw [map_shell_shift_prod hP η]
    exact hf.smul_measure (measure_ne_top η _)
  exact (memLp_map_measure_iff hm.aestronglyMeasurable hT.aemeasurable).1 hm

/-- Realizations of equal sample representatives agree almost everywhere in space
on one full-probability event. -/
theorem ae_ae_shellRealization_congr {f g : ShellSequence d → E}
    (hP : ShellLaw d gamma cstar P) (he : f =ᵐ[P.toMeasure] g) :
    ∀ᵐ ω ∂P.toMeasure, shellRealization f ω =ᵐ[volume] shellRealization g ω :=
  Measure.ae_ae_eq_of_ae_eq_uncurry (ae_shellRealization_congr hP volume he)

/-- Square-integrable observables have square-integrable realizations on
almost every slice of a finite spatial window. -/
theorem ae_memLp_two_shellRealization [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (hP : ShellLaw d gamma cstar P) {f : ShellSequence d → E}
    (hf : Measurable f) (hi : MemLp f 2 P.toMeasure) (η : Measure (Vec d))
    [IsFiniteMeasure η] :
    ∀ᵐ ω ∂P.toMeasure, MemLp (shellRealization f ω) 2 η := by
  have hm := memLp_shellRealization hi hP η
  have hsq := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
  filter_upwards [hsq.prod_right_ae] with ω hω
  have hmeas : Measurable (shellRealization f ω) :=
    (measurable_shellRealization hf).comp measurable_prodMk_left
  exact (memLp_two_iff_integrable_sq_norm hmeas.stronglyMeasurable.aestronglyMeasurable).2 hω

end SpontaneousStochasticity.Grad
