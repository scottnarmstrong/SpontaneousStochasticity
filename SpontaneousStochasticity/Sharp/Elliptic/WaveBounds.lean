module

public import SpontaneousStochasticity.Sharp.Elliptic.Regularity
public import SpontaneousStochasticity.Sharp.Elliptic.Comparison
import SpontaneousStochasticity.Sharp.Interfaces
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolution
import SpontaneousStochasticity.Viscous.Stopped.ZeroBoundary
import SpontaneousStochasticity.Brown.Mollification
import SpontaneousStochasticity.Resolvent.Killed.FluxTests
import SpontaneousStochasticity.Viscous.Exist.Representative
import SpontaneousStochasticity.Brown.Forcing
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Amplitude and Hölder bounds for the potential of a localized wave -/

public section

namespace SpontaneousStochasticity.Sharp.Elliptic

open Homogenization Homogenization.Book.Ch02 MeasureTheory Set Viscous Holdercut
open Algsuperdiff.Section4.Support DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ}

/-- The Euclidean distance is the Euclidean vector norm of the difference. -/
theorem euclideanDist_eq_vecNorm (x y : Vec d) : euclideanDist x y = vecNorm (x - y) := by
  unfold euclideanDist euclideanNorm
  rw [← vecNorm_sq_eq_vecNormSq, Real.sqrt_sq (vecNorm_nonneg _)]

/-- A pointwise half-Hölder constant also bounds the extended seminorm. -/
theorem holdercut_le_of_bound {Q : Set (Vec d)} {g : Vec d → Vec d} {K : ℝ} (_hK : 0 ≤ K)
    (h : ∀ x ∈ Q, ∀ y ∈ Q, vecNorm (g x - g y) ≤ K * Real.sqrt (vecNorm (x - y))) :
    holdercutDataSeminorm Q g ≤ ENNReal.ofReal K := by
  unfold holdercutDataSeminorm
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy => iSup_le fun hxy => ?_
  apply ENNReal.ofReal_le_ofReal
  rw [euclideanDist_eq_vecNorm, euclideanDist_eq_vecNorm, ← Real.sqrt_eq_rpow]
  have he : 0 < Real.sqrt (vecNorm (x - y)) := by
    apply Real.sqrt_pos.mpr
    rw [← euclideanDist_eq_vecNorm]
    exact lt_of_le_of_ne (euclideanDist_nonneg _ _) (fun he => hxy (sub_eq_zero.mp (euclideanNorm_eq_zero_iff.mp he.symm)))
  exact (div_le_iff₀ he).mpr (h x hx y hy)

/-- A bounded function has bounded normalized oscillation, with the same
estimate when the bound holds almost everywhere. -/
theorem oscillation_le_of_ae_bound (z : Vec d) {l B : ℝ} (hl : 0 < l) (hB : 0 ≤ B)
    {u : Vec d → ℝ} (h : ∀ᵐ x ∂volume.restrict (openCube z l), |u x| ≤ B) :
    SpontaneousStochasticity.Classical.normalizedCubeOscillation (openCube z l) u ≤ 2 * B := by
  let Q := openCube z l
  let : IsFiniteMeasure (volume.restrict Q) := (viscousCube_domain z l).isFiniteMeasure_restrict_volume
  have hvol : (volume Q).toReal = l ^ d := by
    rw [SpontaneousStochasticity.Classical.volume_openCube_side z hl, ENNReal.toReal_ofReal (by positivity)]
  have hpos : 0 < (volume Q).toReal := hvol ▸ pow_pos hl d
  have hmean : |volumeAverage Q u| ≤ B := by
    unfold volumeAverage
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
    have hb := norm_integral_le_of_norm_le_const (μ := volume.restrict Q) (f := u)
      (h.mono fun x hx => by simpa only [Real.norm_eq_abs] using hx)
    rw [Real.norm_eq_abs, Measure.real, Measure.restrict_apply_univ] at hb
    calc
      _ ≤ (volume Q).toReal⁻¹ * (B * (volume Q).toReal) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by field_simp
  apply normalizedL2On_le_of_sq_le (by positivity)
  change (volume Q).toReal⁻¹ * (∫ x in Q, (u x - volumeAverage Q u) ^ 2) ≤ _
  have hsq : ∀ᵐ x ∂volume.restrict Q, ‖(u x - volumeAverage Q u) ^ 2‖ ≤ (2 * B) ^ 2 := by
    filter_upwards [h] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hsub := (abs_sub _ _).trans (add_le_add hx hmean)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
  have hi := norm_integral_le_of_norm_le_const hsq
  rw [Real.norm_eq_abs, Measure.real, Measure.restrict_apply_univ] at hi
  calc
    _ ≤ (volume Q).toReal⁻¹ * |∫ x in Q, (u x - volumeAverage Q u) ^ 2| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    _ ≤ (volume Q).toReal⁻¹ * ((2 * B) ^ 2 * (volume Q).toReal) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by field_simp

end SpontaneousStochasticity.Sharp.Elliptic
