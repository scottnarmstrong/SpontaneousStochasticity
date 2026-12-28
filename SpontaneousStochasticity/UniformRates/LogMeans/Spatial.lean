module

public import SpontaneousStochasticity.UniformRates.Interfaces.Averages
import SpontaneousStochasticity.Strongrate.SampleBounds
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.BoundedMeasurableLimit
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.UnitCubeGeometry

/-! # Clipped means on the closed side-three cube -/

public section

namespace SpontaneousStochasticity.UniformRates.LogMeans

open Homogenization MeasureTheory Resolvent Set Pairing
open scoped ENNReal

variable {d : ℕ}

open Filter Topology

/-- The window of radius r about x, clipped to the open cube. -/
abbrev window (x : closure (openCube (0 : Vec d) 3)) (r : ℝ) :=
  Classical.truncatedOpenCube 0 x.1 3 (2 * r)

/-- Spatial mean used in Proposition 7.3. -/
@[expose] noncomputable def mean (v : C(closure (openCube (0 : Vec d) 3), ℝ)) (x : closure (openCube (0 : Vec d) 3)) (r : ℝ) : ℝ :=
  (volume (window x r)).toReal⁻¹ * ∫ y in window x r, pairingClosedMapExtension v y

variable (v : C(closure (openCube (0 : Vec d) 3), ℝ)) (x : closure (openCube (0 : Vec d) 3)) {r : ℝ}

private theorem finite_window (r : ℝ) : volume (window x r) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [Classical.volume_openCube_side _ zero_lt_three]
                          exact ENNReal.ofReal_ne_top)
    (measure_mono (show window x r ⊆ (openCube (0 : Vec d) 3) from inter_subset_right))

private theorem lower (hr : 0 < r) (hr' : r ≤ 1) :
    r ^ d ≤ (volume (window x r)).toReal := by
  have h := (Classical.truncatedOpenCube_volume_bounds (by positivity : 0 < 2 * r)
    (by linarith : 2 * r ≤ 3) x.2).1
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
  simpa only [ENNReal.toReal_ofReal (pow_pos hr d).le] using
    ENNReal.toReal_mono (finite_window x r) h

private theorem close {y : Vec d} (hr : 0 < r) (hy : y ∈ window x r) :
    dist y x.1 < r := by
  have h : y ∈ openCube x.1 (2 * r) := hy.1
  rwa [Classical.openCube_eq_supBall _ (by positivity), Metric.mem_ball,
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h

private theorem integrable_window (r : ℝ) :
    IntegrableOn (pairingClosedMapExtension v) (window x r) :=
  ((continuousOn_pairingClosedMapExtension v).integrableOn_compact
    (killed_openCube_domain (0 : Vec d) 3).isBoundedDomain.isBounded.isCompact_closure).mono_set
      (inter_subset_right.trans subset_closure)

private theorem mean_bound (hr : 0 < r) (hr' : r ≤ 1) {B : ℝ}
    (h : ∀ y ∈ window x r, |v x - pairingClosedMapExtension v y| ≤ B) :
    |v x - mean v x r| ≤ B := by
  let W := window x r
  have hp := (pow_pos hr d).trans_le (lower x hr hr')
  have hf : volume W < ⊤ := lt_top_iff_ne_top.mpr (finite_window x r)
  have he : v x - mean v x r = (volume W).toReal⁻¹ *
      ∫ y in W, v x - pairingClosedMapExtension v y := by
    have hi : Integrable (fun _ : Vec d => v x) (volume.restrict W) := integrableOn_const hf.ne
    rw [integral_sub hi (integrable_window v x r),
      setIntegral_const, smul_eq_mul, Measure.real, mul_sub, ← mul_assoc, inv_mul_cancel₀ hp.ne',
      one_mul]
    rfl
  rw [he, abs_mul, abs_of_pos (inv_pos.mpr hp)]
  refine (mul_le_mul_of_nonneg_left (show |∫ y in W, v x - pairingClosedMapExtension v y| ≤
    B * volume.real W from ?_) (inv_nonneg.mpr hp.le)).trans_eq ?_
  · rw [← Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const hf fun y hy => by
      rw [Real.norm_eq_abs]
      exact h y hy
  · rw [Measure.real, mul_comm B, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]

/-- The means converge at every point of the closure, including corners. -/
theorem tendsto_mean {ρ : ℕ → ℝ} (hρ : ∀ i, 0 < ρ i) (hρ' : ∀ i, ρ i ≤ 1)
    (hlim : Tendsto ρ atTop (𝓝 0)) :
    Tendsto (fun i => mean v x (ρ i)) atTop (𝓝 (v x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.mp
    (continuousOn_pairingClosedMapExtension v x.1 x.2) (ε / 2) (half_pos hε)
  filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with i hi
  rw [dist_comm, Real.dist_eq]
  refine lt_of_le_of_lt (mean_bound v x (hρ i) (hρ' i) ?_) (half_lt_self hε)
  intro y hy
  have hc := h (subset_closure hy.2) ((close x (hρ i) hy).trans hi)
  rw [dist_comm, Real.dist_eq, show pairingClosedMapExtension v x.1 = v x from
    dite_eq_left x.2] at hc
  exact hc.le

/-- A half-Hölder seminorm bound controls the error of the clipped mean. -/
theorem holder_mean (hr : 0 < r) (hr' : r ≤ 1) {B : ℝ} (hB : 0 ≤ B)
    (hv : halfSize v ≤ ENNReal.ofReal B) :
    |v x - mean v x r| ≤ B * ((d : ℝ) * r) ^ (1 / 2 : ℝ) := by
  apply mean_bound v x hr hr'
  intro y hy
  have h := Strongrate.strongrate_rep_holder v hB ((le_add_left le_rfl).trans hv)
    x.1 x.2 y (subset_closure hy.2)
  rw [show pairingClosedMapExtension v x.1 = v x from dite_eq_left x.2] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (euclideanDist_nonneg _ _) ?_ (by norm_num)) hB)
  refine (euclideanDist_le_dimension_mul_dist _ _).trans ?_
  rw [dist_comm]
  exact mul_le_mul_of_nonneg_left (close x hr hy).le (by positivity)

/-- A change of L² class costs the inverse square root of the window volume. -/
theorem mean_change (w : C(closure (openCube (0 : Vec d) 3), ℝ)) (F G : ScalarL2 (openCube (0 : Vec d) 3))
    (hv : pairingClosedMapExtension v =ᵐ[volume.restrict (openCube (0 : Vec d) 3)] F)
    (hw : pairingClosedMapExtension w =ᵐ[volume.restrict (openCube (0 : Vec d) 3)] G)
    (hr : 0 < r) (hr' : r ≤ 1) :
    |mean v x r - mean w x r| ≤ ‖F - G‖ / Real.sqrt (r ^ d) := by
  let W := window x r
  have hs : W ⊆ (openCube (0 : Vec d) 3) := inter_subset_right
  have hm : MeasurableSet W :=
    (killed_openCube_domain x.1 (2 * r)).isOpen.measurableSet.inter
      (killed_openCube_domain (0 : Vec d) 3).isOpen.measurableSet
  have he : mean v x r - mean w x r =
      (volume W).toReal⁻¹ * ∫ y in W, (F - G) y := by
    unfold mean
    rw [← mul_sub, ← integral_sub (integrable_window v x r) (integrable_window w x r)]
    refine congrArg ((volume W).toReal⁻¹ * ·) (integral_congr_ae ?_)
    apply ae_restrict_of_ae_restrict_of_subset hs
    filter_upwards [hv, hw, Lp.coeFn_sub F G] with y hy hy' he'
    rw [hy, hy', he', Pi.sub_apply]
  have hp : 0 < (volume W).toReal := (pow_pos hr d).trans_le (lower x hr hr')
  rw [he, abs_mul, abs_of_pos (inv_pos.mpr hp)]
  have hcs := DivergenceFormProcess.Form.abs_setIntegral_le_norm_mul_sqrt hm hs
    (finite_window x r) (F - G)
  refine (mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hp.le)).trans ?_
  calc
    _ = ‖F - G‖ / Real.sqrt (volume W).toReal := by
      have hp' := Real.sqrt_pos.mpr hp
      field_simp
      rw [Real.sq_sqrt hp.le, mul_comm]
    _ ≤ _ := div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (Real.sqrt_le_sqrt (lower x hr hr'))

end SpontaneousStochasticity.UniformRates.LogMeans
