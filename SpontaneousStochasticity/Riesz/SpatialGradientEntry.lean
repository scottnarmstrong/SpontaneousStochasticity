module

public import SpontaneousStochasticity.Riesz.UnitCubeWeight

/-! # The entries of the gradient projection as spatial Fourier multipliers -/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory EuclideanProjection TranslationSpectral
open scoped ENNReal

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The spatial Fourier multiplier given by one entry of the gradient symbol. -/
@[expose] noncomputable def rieszSpatialGradientEntry (i j : Fin d) :
    Lp H 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp H 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  rieszSpatialMultiplier (measurable_complexGradientSymbol_entry i j)
    (norm_complexGradientSymbol_entry_le i j)

end SpontaneousStochasticity.Riesz
