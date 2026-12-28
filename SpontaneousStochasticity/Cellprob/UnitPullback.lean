module

public import SpontaneousStochasticity.Cellprob.UnitEllipticity
public import Algsuperdiff.Section3.Cutoff.CoefficientFamily
public import Homogenization.Book.Ch02.Theorems.Dilation
import Algsuperdiff.Frozen.Section24.UnitCubeMultiscale.HomogenizationError.UnitCubeHomogenizationErrorCharacterization

/-! # The purely spatial pullback of a cutoff coefficient to the unit cell -/

public section

namespace SpontaneousStochasticity.Cellprob

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Section3 Algsuperdiff.Section3.Cutoff Algsuperdiff.Frozen.Section24

/-- Dilation from scale `m` to the unit cube leaves the center at zero. -/
theorem cellprob_dilate_originCube_to_unit (d : ℕ) (m : ℤ) :
    dilateCube (-m) (originCube d m) = originCube d 0 := by
  simp [dilateCube, originCube]

/-- Pull back the cutoff at scale `m` without changing the viscosity or
amplitude. The unit-cube coefficient is the root of the dilated family. -/
noncomputable def cellUnitCutoffCoeff {d : ℕ} (A : ABKModel d) (m : ℤ) (omega : CutoffSample d) :
    CoeffOn (cubeDomain (originCube d 0)) :=
  ((coefficientCutoffTriadicCoeffFamily A m omega).dilate (-m)).coeffOn (originCube d 0)

/-- The unit-cube pullback has the literal dilated cutoff values a.e. -/
theorem cellUnitCutoffCoeff_ae_eq {d : ℕ} (A : ABKModel d) (m : ℤ) (omega : CutoffSample d) :
    (cellUnitCutoffCoeff A m omega).toCoeffField =ᵐ[volumeMeasureOn (openCubeSet (originCube d 0))]
      (fun x => A.nu • (1 : Mat d) + cutoff m omega ((3 : ℝ) ^ m • x)) := by
  let Q := originCube d m
  let F := coefficientCutoffTriadicCoeffFamily A m omega
  have h := (TriadicCoeffFamily.isDilation_dilate (-m) F Q).coeff_ae_eq
  have H := eventuallyEq_comp_undilate_of_ae_eq (-m)
    (coefficientCutoffTriadicCoeffFamily_coeffOn_aeeq A m omega Q)
  change _ =ᵐ[volumeMeasureOn (openCubeSet (dilateCube (-m) Q))]
      (fun x => (coefficientCutoffCoeffOn A m omega Q).toCoeffField (undilateVec (-m) x)) at H
  have he := h.trans H
  rw [cellprob_dilate_originCube_to_unit] at he
  refine he.mono (fun x hx => hx.trans ?_)
  change (coefficientCutoffCoeffOn A m omega Q).toCoeffField (undilateVec (-m) x) = _
  rw [coefficientCutoffCoeffOn_toCoeffField, coefficientCutoff_apply]
  simp only [undilateVec, triadicDilationFactor, zpow_neg, inv_inv]

/-- The diagonal homogenization error has the same value after purely
spatial dilation. In particular its scalar comparator is unchanged. -/
theorem cellUnitCutoff_error_eq {d : ℕ} [NeZero d]
    (A : ABKModel d) (m : ℤ) (omega : CutoffSample d) (a₀ : Mat d) :
    unitCubeHomogenizationError (1 / 4) .infinity (.finite 2) (cellUnitCutoffCoeff A m omega) a₀ =
      HomogenizationErrorOnCube (originCube d m) (1 / 4) .infinity (.finite 2)
        (coefficientCutoffTriadicCoeffFamily A m omega) a₀ := by
  let Q := originCube d m
  let F := coefficientCutoffTriadicCoeffFamily A m omega
  let G := F.dilate (-m)
  change unitCubeHomogenizationError _ _ _ (G.coeffOn (originCube d 0)) a₀ = _
  rw [unitCubeHomogenizationError_characterization _ _ _ _ _ G (Filter.EventuallyEq.rfl)]
  have he := HomogenizationErrorOnCube_dilate (TriadicCoeffFamily.isDilation_dilate (-m) F)
    Q (1 / 4) .infinity (.finite 2) a₀
  rwa [cellprob_dilate_originCube_to_unit] at he

end SpontaneousStochasticity.Cellprob
