module

public import SpontaneousStochasticity.Scale.Path
public import SpontaneousStochasticity.Viscous.Exist.Occupation
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import SpontaneousStochasticity.Stopped.Occupation

/-! # Change of variables in a single killed occupation -/

public section

namespace SpontaneousStochasticity.Deductions.Covariance

open Homogenization MarkovProcess MeasureTheory Scale Set Viscous
open scoped NNReal ENNReal

noncomputable section

variable {d : ℕ}

/-- The clock substitution includes paths of infinite lifetime. The inverse
clock factor multiplies the old occupation and divides the discount. -/
theorem occupationIntegral_triadic (γ : ℝ) (z c : Vec d) (m : ℤ) (r a : ℝ)
    (f : Vec d → ℝ) (w : ContinuousPath (Vec d)) :
    let s : ℝ := (3 : ℝ) ^ m
    let T : ℝ := (3 : ℝ) ^ ((2 - γ) * (m : ℝ))
    let Q' := openCube (s⁻¹ • (c - z)) (r / s)
    occupationIntegral Q' a f (affinePullbackPath z s T.toNNReal w) =
      T⁻¹ * occupationIntegral (openCube c r) (T⁻¹ * a)
        (fun y => f (s⁻¹ • (y - z))) w := by
  intro s T Q'
  have hT : 0 < T := Real.rpow_pos_of_pos (by norm_num) _
  let W := affinePullbackPath z s T.toNNReal w
  let S := {u : ℝ | 0 ≤ u ∧ ENNReal.ofReal u < w.exitTime (openCube c r)}
  let S' := {u : ℝ | 0 ≤ u ∧ ENNReal.ofReal u < W.exitTime Q'}
  have hS : MeasurableSet S := (measurableSet_le measurable_const measurable_id).inter
    (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
  have hS' : MeasurableSet S' := (measurableSet_le measurable_const measurable_id).inter
    (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
  have he := exitTime_triadic_pullback γ z m c r w
  change w.exitTime (openCube c r) = (ENNReal.ofReal T) * W.exitTime Q' at he
  have hmem (u : ℝ) : T * u ∈ S ↔ u ∈ S' := by
    change (0 ≤ T * u ∧ ENNReal.ofReal (T * u) < w.exitTime (openCube c r)) ↔
      (0 ≤ u ∧ ENNReal.ofReal u < W.exitTime Q')
    rw [he, ENNReal.ofReal_mul hT.le,
      ENNReal.mul_lt_mul_iff_right (ne_of_gt (ENNReal.ofReal_pos.mpr hT)) ENNReal.ofReal_ne_top,
      mul_nonneg_iff_of_pos_left hT]
  let G (u : ℝ) := Real.exp (-(T⁻¹ * a) * u) * f (s⁻¹ • (w u.toNNReal - z))
  let H (u : ℝ) := Real.exp (-a * u) * f (W u.toNNReal)
  change (∫ u in S', H u) = T⁻¹ * ∫ u in S, G u
  rw [← integral_indicator hS', ← integral_indicator hS]
  have hfun : S'.indicator H = fun u => S.indicator G (T * u) := by
    funext u
    by_cases hu : u ∈ S'
    · rw [indicator_of_mem hu, indicator_of_mem ((hmem u).2 hu)]
      change Real.exp (-a * u) * f (s⁻¹ • (w (T.toNNReal * u.toNNReal) - z)) = _
      have hd : -(T⁻¹ * a) * (T * u) = -a * u := by
        field_simp
      simp only [G, hd, Real.toNNReal_mul hT.le]
    · rw [indicator_of_notMem hu, indicator_of_notMem (fun h => hu ((hmem u).1 h))]
  rw [hfun, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hT), smul_eq_mul]

/-- The same substitution holds after averaging over an arbitrary probability law. -/
theorem meanOccupation_triadic (γ : ℝ) (z c : Vec d) (m : ℤ) (r a : ℝ)
    (f : Vec d → ℝ) (hf : Measurable f) (μ : PathLaw d) :
    let s : ℝ := (3 : ℝ) ^ m
    let T : ℝ := (3 : ℝ) ^ ((2 - γ) * (m : ℝ))
    let Q' := openCube (s⁻¹ • (c - z)) (r / s)
    (∫ w, occupationIntegral Q' a f w
      ∂(μ.map (affinePullbackPath z s T.toNNReal)).toMeasure) =
      T⁻¹ * ∫ w, occupationIntegral (openCube c r) (T⁻¹ * a)
        (fun y => f (s⁻¹ • (y - z))) w ∂μ.toMeasure := by
  intro s T Q'
  have hQ' : IsOpen Q' := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
  rw [ProbabilityMeasure.toMeasure_map, integral_map
    (continuous_affinePullbackPath z s T.toNNReal).measurable.aemeasurable
    (Stopped.measurable_occupationIntegral_stopped hQ' a hf).aestronglyMeasurable]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ (occupationIntegral_triadic γ z c m r a f)

end
end SpontaneousStochasticity.Deductions.Covariance
