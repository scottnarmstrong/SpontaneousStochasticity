module

public import SpontaneousStochasticity.Riesz.MatrixMultiplier
public import SpontaneousStochasticity.Classical.CubeGeometry
public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # The unit cube in Euclidean coordinates -/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory Homogenization
open scoped ENNReal FourierTransform RealInnerProductSpace

variable {d : ℕ}

/-- The unit triadic cube in Euclidean coordinates. -/
def rieszUnitCube (d : ℕ) : Set ((EuclideanSpace ℝ (Fin d))) :=
  WithLp.ofLp ⁻¹' openCube (0 : Vec d) 1

private theorem measurableSet_unitOpenCube (d : ℕ) : MeasurableSet (openCube (0 : Vec d) 1) := by
  rw [Classical.openCube_eq_supBall _ zero_lt_one]
  exact Metric.isOpen_ball.measurableSet

theorem measurableSet_rieszUnitCube (d : ℕ) : MeasurableSet (rieszUnitCube d) :=
  (PiLp.volume_preserving_ofLp (Fin d)).measurable (measurableSet_unitOpenCube d)

theorem volume_rieszUnitCube (d : ℕ) : volume (rieszUnitCube d) = 1 := by
  have hc : MeasurableSet (openCube (0 : Vec d) 1) :=
    (measurableSet_unitOpenCube d)
  rw [rieszUnitCube, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hc.nullMeasurableSet,
    Classical.volume_openCube_side _ zero_lt_one, one_pow, ENNReal.ofReal_one]

end SpontaneousStochasticity.Riesz
