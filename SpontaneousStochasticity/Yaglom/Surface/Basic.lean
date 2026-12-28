module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.RightZero
public import SpontaneousStochasticity.Statements.Defs.Yaglom.SphereMean
public import SpontaneousStochasticity.Statements.Defs.AnchoredStream
public import SpontaneousStochasticity.Gauge.Cutoff
public import SpontaneousStochasticity.Yaglom.Sphere.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.Topology.Order.DenselyOrdered
import SpontaneousStochasticity.Gauge.Covariance
import SpontaneousStochasticity.Yaglom.Sphere.Moment

/-! # Signed samples, positive-radius limits, and normalized direction averages -/

public section

namespace SpontaneousStochasticity.Yaglom

open Filter Homogenization MeasureTheory
open scoped ENNReal Topology Matrix.Norms.Elementwise

/-- Negating the regular sample negates the anchored stream. -/
theorem anchoredStream_negate {d : ℕ} {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : OmegaReg d gamma) :
    anchoredStream hg (Gauge.negateOmegaReg j) = fun x => -anchoredStream hg j x :=
  funext (Gauge.anchoredStream_negate_omegaReg hg j)

/-- The positive-subtype filter maps to the right neighborhood of zero. -/
theorem rightZero_map_val :
    Filter.map (Subtype.val : PosReal → ℝ) rightZero = 𝓝[Set.Ioi 0] (0 : ℝ) := by
  unfold rightZero
  apply Filter.map_comap_of_mem
  have hrange : Set.range (Subtype.val : PosReal → ℝ) = Set.Ioi 0 := Subtype.range_coe
  rw [hrange]
  exact self_mem_nhdsWithin

/-- The filter of positive radii tending to zero is nontrivial. -/
theorem rightZero_neBot : rightZero.NeBot := by
  apply (Filter.map_neBot_iff (Subtype.val : PosReal → ℝ)).mp
  rw [rightZero_map_val]
  exact nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩

/-- For a positive-valued family, ambient convergence to zero is right convergence. -/
theorem tendsto_rightZero_iff {α : Type*} {l : Filter α} (R : α → PosReal) :
    Tendsto R l rightZero ↔ Tendsto (fun a => (R a).1) l (𝓝 0) := by
  rw [rightZero, Filter.tendsto_comap_iff, tendsto_nhdsWithin_iff]
  exact and_iff_left (Filter.Eventually.of_forall fun a => (R a).2)

/-- The coercion of positive radii preserves convergence to infinity. -/
theorem tendsto_posReal_val_atTop :
    Tendsto (Subtype.val : PosReal → ℝ) (Filter.comap Subtype.val atTop) atTop := tendsto_comap

/-- `directionMeasure` and `Sphere.dirMeasure` give the same direction measure. -/
theorem directionMeasure_eq_dirMeasure (d : ℕ) :
    directionMeasure d = Sphere.dirMeasure d := rfl

/-- In positive dimension the direction measure is a probability measure. -/
theorem directionMeasure_isProbabilityMeasure {d : ℕ} (hd : 1 ≤ d) :
    IsProbabilityMeasure (directionMeasure d) := Sphere.dirMeasure_isProbabilityMeasure hd

/-- A ball of positive radius has positive volume. -/
theorem sepBall_volume_pos (d : ℕ) (r : PosReal) :
    0 < (volume : Measure (EVec d)).real (Metric.ball 0 r.1) := Sphere.ball_volume_pos d r.2

/-- Ball volume scales by the radius to the power of the dimension. -/
theorem sepBall_volume_scaling (d : ℕ) (r : PosReal) :
    (volume : Measure (EVec d)).real (Metric.ball 0 r.1) =
      (volume : Measure (EVec d)).real (Metric.ball 0 1) * r.1 ^ d :=
  (Sphere.ball_volume_scaling d r.2).trans (mul_comm _ _)

/-- The antipodal map preserves the normalized direction measure. -/
theorem measurePreserving_directionMeasure_antipodal {d : ℕ} :
    MeasurePreserving (fun e : UnitSphere d => (⟨-e.1, by simp⟩ : UnitSphere d))
      (directionMeasure d) (directionMeasure d) := Sphere.measurePreserving_dirMeasure_neg

/-- The spherical mean is invariant under the antipodal map. -/
theorem sphereMean_antipodal {d : ℕ} (a : UnitSphere d → ℝ) :
    sphereMean (fun e => a ⟨-e.1, by simp⟩) = sphereMean a := Sphere.integral_dirMeasure_neg a

/-- The mean square of a directional projection is the squared norm divided by dimension. -/
theorem sphereMean_second_moment {d : ℕ} (hd : 1 ≤ d) (z : EVec d) :
    Integrable (fun e : UnitSphere d => (inner ℝ e.1 z)^2) (directionMeasure d) ∧
    sphereMean (fun e : UnitSphere d => (inner ℝ e.1 z)^2) = ‖z‖^2 / (d : ℝ) :=
  Sphere.dirMeasure_second_moment hd z

/-- The spherical second moment commutes with the spatial integral for an L² field. -/
theorem sphereMean_second_moment_memLp {d : ℕ} (hd : 1 ≤ d) {X : Type*} [MeasurableSpace X]
    (mu : Measure X) (Z : X → EVec d) (hZ : MemLp Z 2 mu) :
    Integrable (fun e : UnitSphere d => ∫ x, (inner ℝ e.1 (Z x))^2 ∂mu) (directionMeasure d) ∧
    sphereMean (fun e : UnitSphere d => ∫ x, (inner ℝ e.1 (Z x))^2 ∂mu) =
      (∫ x, ‖Z x‖^2 ∂mu) / (d : ℝ) :=
  Sphere.dirMeasure_second_moment_memLp hd Z hZ

end SpontaneousStochasticity.Yaglom
