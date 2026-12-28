module

public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Homogenization.Sobolev.Foundations.CoerciveH1
import Homogenization.Sobolev.Foundations.CoerciveH1Dilation
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Trace.Density

/-!
# Rescaling of the centered potential

The unit cube has Lebesgue mass one, so integration after pullback from a
positive real dilate gives the spatial average on the dilate.
-/

public section

namespace SpontaneousStochasticity.Flux

open Homogenization MeasureTheory
open scoped Pointwise

variable {d : ℕ}

local notation "Q₀" => openCube (0 : Vec d) 1

/-- The spatial normalization for real dilates in Appendix A. -/
theorem flux_unitCube_integral_comp_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : Vec d → E) {R : ℝ} (hR : 0 < R) :
    (∫ x in Q₀, f (R • x)) = (volume.real (R • Q₀))⁻¹ • ∫ x in R • Q₀, f x := by
  have hvol : volume (R • Q₀) = ENNReal.ofReal (R ^ d) := by
    rw [Measure.addHaar_smul_of_nonneg volume hR.le, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin, Classical.volume_openCube_side _ zero_lt_one]
    simp
  rw [Measure.setIntegral_comp_smul_of_pos volume f Q₀ hR,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, measureReal_def, hvol,
    ENNReal.toReal_ofReal (pow_nonneg hR.le d)]

/-- The mean-zero rescaled potential used in Appendix A. -/
noncomputable def fluxCenteredPotential [IsFiniteMeasure (volumeMeasureOn Q₀)]
    {R : ℝ} (hR : 0 < R) (u : H1Function (R • Q₀)) : H1MeanZeroFunction Q₀ :=
  (u.undilateSet hR rfl).toMeanZero

/-- The subtracted mean is taken on the actual dilated cube. -/
theorem fluxCenteredPotential_apply [IsFiniteMeasure (volumeMeasureOn Q₀)]
    {R : ℝ} (hR : 0 < R) (u : H1Function (R • Q₀)) (x : Vec d) :
    (fluxCenteredPotential hR u).toH1Function x =
      R⁻¹ * (u (R • x) - integralAverage (R • Q₀) u) := by
  rw [fluxCenteredPotential, H1Function.toMeanZero_toH1Function, H1Function.subAverage_apply]
  have hfun : (fun y => (u.undilateSet hR rfl) y) = fun y : Vec d => R⁻¹ * u (R • y) :=
    funext (u.undilateSet_toFun hR rfl)
  have hvol : volume.real Q₀ = 1 := by
    rw [measureReal_def, Classical.volume_openCube_side _ zero_lt_one]
    simp
  rw [show (u.undilateSet hR rfl) x = R⁻¹ * u (R • x) from u.undilateSet_toFun hR rfl x]
  have havg : integralAverage Q₀ (u.undilateSet hR rfl) =
      R⁻¹ * integralAverage (R • Q₀) u := by
    change (volume.real Q₀)⁻¹ * (∫ y in Q₀, (u.undilateSet hR rfl) y) = _
    rw [hvol, inv_one, one_mul, hfun, integral_const_mul, flux_unitCube_integral_comp_smul u hR]
    rfl
  rw [havg, mul_sub]

/-- The factor on the potential cancels the derivative of the dilation. -/
theorem fluxCenteredPotential_grad [IsFiniteMeasure (volumeMeasureOn Q₀)]
    {R : ℝ} (hR : 0 < R) (u : H1Function (R • Q₀)) (x : Vec d) :
    (fluxCenteredPotential hR u).toH1Function.grad x = u.grad (R • x) := by
  rw [fluxCenteredPotential, H1Function.toMeanZero_toH1Function, H1Function.grad_subAverage]
  exact u.undilateSet_grad hR rfl x

end SpontaneousStochasticity.Flux
