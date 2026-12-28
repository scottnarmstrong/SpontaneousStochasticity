module

public import SpontaneousStochasticity.Riesz.MatrixMultiplier
public import SpontaneousStochasticity.TranslationSpectral.ShellConsequences
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The centered contribution to the box error

The inverse frequency map tends to zero, and the Euclidean symbol is
continuous away from the zero frequency. The spectral measure of a
centered shell observable does not charge that exceptional point.
-/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory EuclideanProjection TranslationSpectral Filter
open scoped ENNReal RealInnerProductSpace Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- A centered shell observable has no zero-frequency spectral mass. -/
theorem shellSpectralMeasure_zero_of_mean_zero (hP : ShellLaw d gamma cstar P)
    (f : Lp ℂ 2 P.toMeasure) (hf : (∫ j, f j ∂P.toMeasure) = 0) :
    (shellSpectralMeasure hP f : Measure (EuclideanSpace ℝ (Fin d))) {0} = 0 := by
  have h := inner_unitarySpectralProjection (shellEuclideanTranslation hP)
    (shellEuclideanTranslation_zero hP) (shellEuclideanTranslation_add hP)
    (continuous_shellEuclideanTranslation hP) {(0 : EuclideanSpace ℝ (Fin d))}
    (measurableSet_singleton _) f
  change inner ℂ f (shellSpectralProjection hP {0} (measurableSet_singleton _) f) =
    (((shellSpectralMeasure hP f : Measure (EuclideanSpace ℝ (Fin d))).real {0} : ℝ) : ℂ) at h
  have hz : Lp.const 2 P.toMeasure (0 : ℂ) = 0 := by
    apply Lp.ext
    exact (Lp.coeFn_const (p := 2) (μ := P.toMeasure) (c := (0 : ℂ))).trans
      (Lp.coeFn_zero _ _ _).symm
  rw [shellSpectralProjection_zero_eq_mean hP f, hf, hz, inner_zero_right,
    Eq.comm, Complex.ofReal_eq_zero, measureReal_def, ENNReal.toReal_eq_zero_iff] at h
  exact h.resolve_right (measure_ne_top _ _)

end SpontaneousStochasticity.Riesz
