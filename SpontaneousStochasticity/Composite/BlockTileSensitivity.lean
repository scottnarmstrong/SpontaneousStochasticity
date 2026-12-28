module

public import SpontaneousStochasticity.Composite.BlockSensitivity
public import Algsuperdiff.Section3.Provider.BadEvents.IncrementGaugeTwoIndex
public import Algsuperdiff.Section3.Provider.BadEvents.LambdaCovariance
public import SpontaneousStochasticity.Blocks.Fields
import Algsuperdiff.Section4.Provider.Annular.ErrorTransport
import Algsuperdiff.Section24.Sensitivity.Provider.Multiscale.UnitCubeTransfer
import SpontaneousStochasticity.Gauge.Cutoff

/-! # The rescaled response of a neutral block tile -/

public section

namespace SpontaneousStochasticity.Composite

open Algsuperdiff.Section3 Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section3.Provider.BadEvents Algsuperdiff.Frozen.Section24
open Homogenization Homogenization.Book.Ch02 MeasureTheory

/-- On the regular event, the unit-cube perturbation of a cutoff coefficient
by the rescaled upper band is the rescaled neutral coefficient. -/
theorem composite_neutralBlock_unitCube_eq {d : ℕ} (M : ABKModel d)
    {gamma : ℝ} (hg : 0 < gamma) (Q : TriadicCube d) (m h h₀ : ℤ)
    (hh : h₀ ≤ h) (j : OmegaReg d gamma) :
    let ω := Gauge.cutoffSampleOfOmegaReg hg j
    let a := unitRescaledCutoffCoeff M Q m ω
    let k := incrementUnitCube₂ Q (m + h₀) (m + h) ω
    (perturbCoeffOn (cubeDomain (originCube d 0)) a k.toLInfSkewMatrixFieldOn 1).toCoeffField
        =ᵐ[volumeMeasureOn (openCubeSet (originCube d 0))]
      (fun y : Vec d => Blocks.neutralBlockCoefficient hg M.nu m h h₀ j
        (((3 : ℝ) ^ Q.scale) • y + triadicCubeShift Q)) := by
  intro ω a k
  filter_upwards [unitRescaledCutoffCoeff_toCoeffField_ae_eq M Q m ω] with y hy
  rw [Algsuperdiff.Section24.Sensitivity.Provider.Multiscale.perturbCoeffOn_toCoeffField, one_smul]
  change a.toCoeffField y = _ at hy
  rw [hy, Blocks.neutralBlockCoefficient]
  congr 1
  change (incrementUnitCube₂ Q (m + h₀) (m + h) ω).toLInfSkewMatrixFieldOn.1.1 y = _
  rw [incrementUnitCube₂_value Q (show m + h₀ ≤ m + h by omega)]
  exact cutoff_sub_cutoff_eq_finiteShellIncrement ω (by omega) _

/-- On each tile, the base error and ellipticity in the rescaled response
bound are the corresponding literal observables on the original cube.
The band contribution is measured by its scaled derivatives and unit-cube
L² size. -/
theorem composite_block_tile_sensitivity {d : ℕ} (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (Q : TriadicCube d) (m h h₀ : ℤ)
      (ω : CutoffSample d) (e : Vec d), vecNorm e = 1 →
      let S := Annealed.sigmaBar M m
      let k := incrementUnitCube₂ Q (m + h₀) (m + h) ω
      let a := unitRescaledCutoffCoeff M Q m ω
      let L := S.1 * (lambdaSq Q (1 / 512) (.finite 2)
        (coefficientCutoffTriadicCoeffFamily M m ω))⁻¹
      let H := S.1⁻¹ * incrementOscGauge₂ Q (m + h₀) (m + h) ω
      let K := S.1⁻¹ * k.valueL2
      let E := HomogenizationErrorOnCube Q (1 / 512) (.finite 2) (.finite 2)
        (coefficientCutoffTriadicCoeffFamily M m ω) (scalarMatrix S.1)
      responseJ (cubeDomain (originCube d 0))
          (perturbCoeffOn (cubeDomain (originCube d 0)) a k.toLInfSkewMatrixFieldOn 1)
          ((Real.sqrt S.1)⁻¹ • e) (Real.sqrt S.1 • e)
        ≤ C * Real.rpow (1 + H * L) (1 / 255) * E ^ 2 +
          C * Real.rpow (1 + H * L) (1 / 255) * (L * K ^ 2) +
          C * H ^ 2 + C * min 1 (H * L) ^ 2 := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, hresp⟩ := block_unitCube_response_sensitivity hd
  refine ⟨C, hC, ?_⟩
  intro M Q m h h₀ ω e he S k a L H K E
  let H₀ := S.1⁻¹ * k.gradientW1Infinity
  have hL : 0 ≤ L := mul_nonneg S.2.le (inv_nonneg.mpr (lambdaSq_nonneg Q
    (coefficientCutoffTriadicCoeffFamily M m ω) (by norm_num) (by norm_num)))
  have hH₀ : 0 ≤ H₀ := mul_nonneg (inv_nonneg.mpr S.2.le)
    ((ENNReal.toReal_nonneg).trans (le_max_left _ _))
  have hHH : H₀ ≤ H := mul_le_mul_of_nonneg_left
    (gradientW1Infinity_incrementUnitCube₂_le Q (m + h₀) (m + h) ω) (inv_nonneg.mpr S.2.le)
  have hlam : unitCubeLambda (1 / 512) (.finite 2) a =
      lambdaSq Q (1 / 512) (.finite 2) (coefficientCutoffTriadicCoeffFamily M m ω) :=
    unitCubeLambda_unitRescaledCutoffCoeff M Q m _ _ ω
  have hE : unitCubeHomogenizationError (1 / 512) (.finite 2) (.finite 2) a (scalarMatrix S.1) = E :=
    (Algsuperdiff.Section4.Provider.Annular.unitCubeHomogenizationError_unitRescaledCutoffCoeff
      M Q m _ _ _ _ ω).trans
      (homogenizationErrorOnCube_translateCutoffSample M m Q _ _ _ _ ω).symm
  have hb := hresp a k S e he
  dsimp only at hb
  rw [hlam, hE] at hb
  have hpow : Real.rpow (1 + H₀ * L) (1 / 255) ≤ Real.rpow (1 + H * L) (1 / 255) := by
    exact Real.rpow_le_rpow (by positivity)
      (add_le_add_right (mul_le_mul_of_nonneg_right hHH hL) _) (by norm_num)
  have hmin : min 1 (H₀ * L) ≤ min 1 (H * L) :=
    min_le_min le_rfl (mul_le_mul_of_nonneg_right hHH hL)
  have hmin₀ : 0 ≤ min 1 (H₀ * L) := le_min zero_le_one (mul_nonneg hH₀ hL)
  refine hb.trans (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC.le) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC.le)
      (mul_nonneg hL (sq_nonneg _))
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH₀ hHH 2) hC.le
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmin₀ hmin 2) hC.le

end SpontaneousStochasticity.Composite
