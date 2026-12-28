module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Euclidean direction measure -/

public section

open MeasureTheory
open scoped ENNReal

namespace SpontaneousStochasticity.Yaglom.Sphere

/-- The real Euclidean space of dimension `d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The unit sphere in the real Euclidean space of dimension `d`. -/
abbrev S (d : ℕ) := Metric.sphere (0 : E d) 1

/-- The normalized direction measure induced by Lebesgue measure. -/
@[expose] noncomputable def dirMeasure (d : ℕ) : Measure (S d) :=
  ((volume : Measure (E d)).toSphere Set.univ)⁻¹ • (volume : Measure (E d)).toSphere

end SpontaneousStochasticity.Yaglom.Sphere
