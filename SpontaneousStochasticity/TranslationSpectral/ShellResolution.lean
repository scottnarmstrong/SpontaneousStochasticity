module

public import SpontaneousStochasticity.TranslationSpectral.StrongContinuity
public import SpontaneousStochasticity.TranslationSpectral.ProjectionMeasure
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The joint spectral resolution on the shell sample

The shell shift takes vectors in the canonical `Vec d` carrier. Its Fourier
frequency space uses the Euclidean scalar product, in which the source phase
is `exp (i ξ ⋅ x)`.
-/

public section

namespace SpontaneousStochasticity.TranslationSpectral

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory
open scoped ENNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The shell translation action written in Euclidean Fourier coordinates. -/
@[expose] noncomputable def shellEuclideanTranslation (hP : ShellLaw d gamma cstar P)
    (x : EuclideanSpace ℝ (Fin d)) : Lp ℂ 2 P.toMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 P.toMeasure :=
  shellTranslation hP (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ) x)

theorem shellEuclideanTranslation_zero (hP : ShellLaw d gamma cstar P)
    (f : Lp ℂ 2 P.toMeasure) :
    shellEuclideanTranslation hP 0 f = f := by
  unfold shellEuclideanTranslation
  rw [map_zero, shellTranslation_zero]

theorem shellEuclideanTranslation_add (hP : ShellLaw d gamma cstar P)
    (x y : EuclideanSpace ℝ (Fin d)) (f : Lp ℂ 2 P.toMeasure) :
    shellEuclideanTranslation hP (x + y) f =
      shellEuclideanTranslation hP x (shellEuclideanTranslation hP y f) := by
  unfold shellEuclideanTranslation
  rw [map_add, shellTranslation_add]

theorem continuous_shellEuclideanTranslation (hP : ShellLaw d gamma cstar P)
    (f : Lp ℂ 2 P.toMeasure) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) => shellEuclideanTranslation hP x f) :=
  (continuous_shellTranslation hP f).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).continuous

/-- The diagonal scalar resolution of the shell translations. -/
@[expose] noncomputable def shellSpectralMeasure (hP : ShellLaw d gamma cstar P) (f : Lp ℂ 2 P.toMeasure) :
    FiniteMeasure (EuclideanSpace ℝ (Fin d)) :=
  unitaryCoefficientMeasure (shellEuclideanTranslation hP) (shellEuclideanTranslation_zero hP)
    (shellEuclideanTranslation_add hP) f (continuous_shellEuclideanTranslation hP f)

/-- The shell spectral projection assigned to a Borel frequency set. -/
@[expose] noncomputable def shellSpectralProjection (hP : ShellLaw d gamma cstar P)
    (s : Set (EuclideanSpace ℝ (Fin d))) (hs : MeasurableSet s) :
    Lp ℂ 2 P.toMeasure →L[ℂ] Lp ℂ 2 P.toMeasure :=
  unitarySpectralProjection (shellEuclideanTranslation hP) (shellEuclideanTranslation_zero hP)
    (shellEuclideanTranslation_add hP) (continuous_shellEuclideanTranslation hP) s hs

/-- Negating the shell sample preserves a.e. vanishing off a sign-invariant event. -/
theorem ae_negation_zero_off_signInvariant (hP : ShellLaw d gamma cstar P) {A : Set (ShellSequence d)}
    (hA : SignInvariant A) (f : Lp ℂ 2 P.toMeasure)
    (hf : ∀ᵐ j ∂P.toMeasure, j ∉ A → f j = 0) :
    ∀ᵐ j ∂P.toMeasure, j ∉ A →
      Lp.compMeasurePreserving ShellField.negateSequence (Shell.measurePreserving_negate hP) f j = 0 := by
  let hneg := Shell.measurePreserving_negate hP
  filter_upwards [Lp.coeFn_compMeasurePreserving f hneg,
    hneg.quasiMeasurePreserving.ae hf] with j h₁ h₂ hj
  rw [h₁]
  exact h₂ (fun hn => hj ((hA j).mp hn))

end SpontaneousStochasticity.TranslationSpectral
