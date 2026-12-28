module

public import SpontaneousStochasticity.Classical.CubeGeometry
public import Algsuperdiff.Section4.Support.NormalizedL2
public import Mathlib.MeasureTheory.Function.L2Space
import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.CampanatoTelescope
import Mathlib.MeasureTheory.Covering.Differentiation

/-! # Comparison and differentiation of local means -/

public section

open Homogenization MeasureTheory Set Filter
open Algsuperdiff.Section4.Support (normalizedL2On)
open scoped ENNReal Topology

namespace SpontaneousStochasticity.Classical

variable {d : ℕ}

/-- The volume-normalized oscillation after subtracting the mean on the same set. -/
@[expose] noncomputable def normalizedCubeOscillation (A : Set (Vec d))
    (u : Vec d → ℝ) : ℝ :=
  normalizedL2On A (fun x ↦ u x - volumeAverage A u)

/-- The change of a mean under restriction to a subset is bounded by the normalized
oscillation on the larger set times the square root of the volume ratio. -/
theorem campanato_mean_sub_le {A B : Set (Vec d)} (hA : MeasurableSet A) (hAB : A ⊆ B)
    (hAfin : volume A ≠ ∞) (hBfin : volume B ≠ ∞)
    (hApos : 0 < (volume A).toReal) (hBpos : 0 < (volume B).toReal)
    {u : Vec d → ℝ} (hu : MemLp u 2 (volume.restrict B)) :
    dist (volumeAverage A u) (volumeAverage B u) ≤
      Real.sqrt ((volume B).toReal / (volume A).toReal) * normalizedCubeOscillation B u := by
  let : IsFiniteMeasure (volume.restrict B) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr hBfin⟩
  have hui : IntegrableOn u B := hu.integrable one_le_two
  have hm : MemLp (fun x ↦ u x - volumeAverage B u) 2 (volume.restrict B) :=
    hu.sub (memLp_const _)
  have hsq : IntegrableOn (fun x ↦ (u x - volumeAverage B u) ^ 2) B :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
  rw [Real.dist_eq]
  exact Algsuperdiff.StochasticProcess.Common.Regularity.Ported.abs_volumeAverage_sub_windowAverage_le
    hA hAB hBpos hApos hAfin (hui.mono_set hAB) (hsq.mono_set hAB) hsq

private theorem average_supBall_eq_closedBall (x : Vec d) {r : ℝ} (hr : 0 < r)
    (u : Vec d → ℝ) :
    volumeAverage (Metric.ball x r) u = ⨍ y in Metric.closedBall x r, u y := by
  have he : Metric.ball x r =ᵐ[(volume : Measure (Vec d))] Metric.closedBall x r := by
    refine ae_eq_of_subset_of_measure_ge Metric.ball_subset_closedBall ?_
      Metric.isOpen_ball.measurableSet.nullMeasurableSet ?_
    · rw [Real.volume_pi_ball x hr, Real.volume_pi_closedBall x hr.le]
    · rw [Real.volume_pi_closedBall x hr.le]
      exact ENNReal.ofReal_ne_top
  calc
    volumeAverage (Metric.ball x r) u = ⨍ y in Metric.ball x r, u y := by
      rw [volumeAverage, setAverage_eq, smul_eq_mul, measureReal_def]
    _ = _ := setAverage_congr he

/-- A sequence of truncated-cube averages at interior points differentiates any
square-integrable function on the ambient cube. -/
theorem campanato_ae_tendsto_truncated_average {R : ℝ} (hR : 0 < R)
    (y : Vec d) {u : Vec d → ℝ} (hu : MemLp u 2 (volume.restrict (openCube y R)))
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrzero : Tendsto r atTop (𝓝 0)) :
    ∀ᵐ x ∂volume.restrict (openCube y R),
      Tendsto (fun n ↦ volumeAverage (truncatedOpenCube y x R (r n)) u) atTop (𝓝 (u x)) := by
  let Q := openCube y R
  have ho : IsOpen Q := by
    change IsOpen (openCube y R)
    rw [openCube_eq_supBall y hR]
    exact Metric.isOpen_ball
  let : IsFiniteMeasure (volume.restrict Q) := ⟨by
    rw [Measure.restrict_apply_univ]
    change volume (openCube y R) < ∞
    rw [volume_openCube_side y hR]
    exact ENNReal.ofReal_lt_top⟩
  have hui : IntegrableOn u Q := hu.integrable one_le_two
  have hU := (hui.integrable_indicator ho.measurableSet).locallyIntegrable
  have hd := (Besicovitch.vitaliFamily (volume : Measure (Vec d))).ae_tendsto_average hU
  have hrad : Tendsto (fun n ↦ r n / 2) atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa only [zero_div] using hrzero.div_const 2,
      Filter.Eventually.of_forall fun n ↦ half_pos (hr n)⟩
  filter_upwards [ae_restrict_of_ae hd, ae_restrict_mem (μ := volume) ho.measurableSet] with x hx hxQ
  have hc := (hx.comp (Besicovitch.tendsto_filterAt (volume : Measure (Vec d)) x)).comp hrad
  rw [indicator_of_mem hxQ] at hc
  apply hc.congr'
  obtain ⟨ε, hε, hεQ⟩ := Metric.isOpen_iff.mp ho x hxQ
  have hsmall : ∀ᶠ n in atTop, r n / 2 < ε :=
    (tendsto_order.mp ((tendsto_nhdsWithin_iff.mp hrad).1)).2 _ hε
  filter_upwards [hsmall] with n hn
  have hsub : Metric.ball x (r n / 2) ⊆ Q :=
    (Metric.ball_subset_ball hn.le).trans hεQ
  change (⨍ t in Metric.closedBall x (r n / 2), Q.indicator u t) =
     volumeAverage (truncatedOpenCube y x R (r n)) u
  rw [← average_supBall_eq_closedBall x (half_pos (hr n)), truncatedOpenCube,
    openCube_eq_supBall x (hr n), inter_eq_left.mpr hsub, volumeAverage, volumeAverage]
  congr 1
  apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
  exact fun t ht ↦ indicator_of_mem (hsub ht) _

end SpontaneousStochasticity.Classical
