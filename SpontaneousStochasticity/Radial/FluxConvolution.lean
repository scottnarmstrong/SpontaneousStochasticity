module

public import SpontaneousStochasticity.Radial.Mollifier
public import Mathlib.Analysis.Convolution
public import Homogenization.Sobolev.L2Ambient
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The coordinate integral reads the vector convolution -/

public section

namespace SpontaneousStochasticity.Radial

open Homogenization MeasureTheory
open scoped Convolution

/-- The flux readout agrees with the Bochner convolution of its zero
extension. The scalar coordinates can be read under the integral because
both the shifted kernel and the local flux are square integrable. -/
theorem radial_flux_convolution_eq {d : ℕ} (z : Vec d) (m : ℤ) {U : Set (Vec d)}
    (hU : MeasurableSet U) (ζ : Vec d → ℝ) (hζ : Continuous ζ) (hcs : HasCompactSupport ζ)
    {F : Vec d → Vec d} (hF : MemVectorL2 U F) :
    (radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      U.indicator (fun x => HilbertVec.ofVec (F x))) z =
      HilbertVec.ofVec (fun i => ∫ x in U, radialMollifier ζ m (z - x) * F x i) := by
  let κ := radialMollifier ζ m
  have hr : 0 < (3 : ℝ) ^ m := by positivity
  have hscale : Continuous (fun x : Vec d => ((3 : ℝ) ^ m)⁻¹ • x) := by fun_prop
  have hκ : Continuous κ := continuous_const.mul (hζ.comp hscale)
  have hκcs : HasCompactSupport κ := (hcs.comp_smul (inv_ne_zero hr.ne')).mul_left
  have hκ₂ : MemLp κ 2 volume := hκ.memLp_of_hasCompactSupport hκcs
  have hF₂ := memHilbertVectorL2_hilbertifyVecField hF
  have hk₂ : MemLp (fun x => κ (z - x)) 2 (volume.restrict U) :=
    (hκ₂.comp_measurePreserving (volume.measurePreserving_sub_left z)).restrict U
  have hI : IntegrableOn (fun x => κ (z - x) • HilbertVec.ofVec (F x)) U :=
    memLp_one_iff_integrable.mp (MemLp.of_bilin (r := 1)
      (b := fun a : ℝ => fun b : HilbertVec d => a • b) (c := 1)
      hk₂ hF₂ continuous_smul (by filter_upwards with x; simp [nnnorm_smul]))
  rw [convolution_lsmul_swap]
  have he : (fun x => κ (z - x) • U.indicator (fun y => HilbertVec.ofVec (F y)) x) =
      U.indicator (fun x => κ (z - x) • HilbertVec.ofVec (F x)) := by
    funext x
    by_cases hx : x ∈ U <;> simp [hx]
  rw [he, integral_indicator hU]
  ext i
  let L : HilbertVec d →L[ℝ] ℝ := PiLp.proj _ _ i
  change L (∫ x in U, κ (z - x) • HilbertVec.ofVec (F x)) = _
  rw [← L.integral_comp_comm hI]
  simp only [map_smul, smul_eq_mul]
  rfl

end SpontaneousStochasticity.Radial
