module

public import SpontaneousStochasticity.Blocks.FieldClass
public import SpontaneousStochasticity.Blocks.RetainedSums
public import Algsuperdiff.Section3.Cutoff.Finite
import SpontaneousStochasticity.Blocks.CutoffMoments
import SpontaneousStochasticity.Blocks.FieldSymmetry
import SpontaneousStochasticity.Blocks.RestrictionIndependence
import SpontaneousStochasticity.Blocks.ValueMoments
import Algsuperdiff.Section3.Provider.Stream.LargeCubeLinfty

/-! # Cutoff and finite-increment membership in the stationary field class -/

public section

namespace SpontaneousStochasticity.Blocks

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section3.Provider.Stream Homogenization MeasureTheory

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The stationary cutoff at level `r` has the prescribed range. -/
theorem retainedShellSum_cutoff_isStationarySkewField (hP : ShellLaw d gamma cstar P)
    (r : ℤ) :
    IsStationarySkewField P (fun j x => retainedShellSum r ∅ ∅ j x)
      (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r) := by
  refine ⟨retainedShellSum_measurable_realization r ∅ ∅,
    fun j => (retainedShellSum r ∅ ∅ j).continuous,
    retainedShellSum_skew r ∅ ∅, fun v j x => retainedShellSum_translate r ∅ ∅ j v x,
    fun p hp => retainedShellSum_unitCube_memLp hP r p hp,
    retainedShellSum_law_negate hP r ∅ ∅, retainedShellSum_law_rotate hP r ∅ ∅, ?_⟩
  intro U V _ _ hsep
  exact retainedShellSum_restriction_indep hP r ∅ ∅ hsep

/-- Finite increments with all indices at most `r` have the prescribed range. -/
theorem finiteShellIncrement_isStationarySkewField (hP : ShellLaw d gamma cstar P)
    (a b r : ℤ) (hab : a < b) (hbr : b ≤ r) :
    IsStationarySkewField P (fun j x => finiteShellIncrement j a b x)
      (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r) := by
  refine ⟨finiteShellIncrement_measurable_realization a b,
    fun j => continuous_finite_increment j a b,
    fun j x => finiteShellIncrement_skew j a b x,
    fun v j x => finiteShellIncrement_translateShellSeq v j a b x,
    fun p hp => finiteShellIncrement_unitCube_memLp hP a b hab.le p hp,
    finiteShellIncrement_law_negate hP a b, finiteShellIncrement_law_rotate hP a b, ?_⟩
  intro U V _ _ hsep
  exact finiteShellIncrement_restriction_indep hP a b r hbr hsep

end SpontaneousStochasticity.Blocks
