module

public import SpontaneousStochasticity.Interfaces.Current
import SpontaneousStochasticity.Cellpair.GradientMean
import SpontaneousStochasticity.Cellpair.CurrentRestriction
import SpontaneousStochasticity.Cellpair.FiniteMinkowski
import Homogenization.Besov.Poincare.Projection
import SpontaneousStochasticity.Cellpair.ProjectionPairing
import SpontaneousStochasticity.Cellpair.OpenTelescope
import Mathlib.Analysis.SpecificLimits.Normed
import SpontaneousStochasticity.Cellpair.HolderProjection
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import SpontaneousStochasticity.Cellpair.TrialEnergy
import SpontaneousStochasticity.Cellprob.Factors
import Homogenization.Ambient.HilbertFinite
import Homogenization.Book.Ch02.MultiscaleEllipticity
import Homogenization.Ambient.CoefficientFieldHilbert
import Homogenization.CoarseGraining.SharpBlockBounds.DiagonalSandwich
import SpontaneousStochasticity.Cellpair.Cost
import SpontaneousStochasticity.Cellpair.DoubledDensity
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import SpontaneousStochasticity.Cellpair.CoarseComparison
import SpontaneousStochasticity.Viscous.Data.Series
import SpontaneousStochasticity.Cellpair.H1Projection
import SpontaneousStochasticity.Statements.Defs.CurrentEnergy
import SpontaneousStochasticity.Gauge.Cutoff
import SpontaneousStochasticity.Cellpair.CellInequality
import SpontaneousStochasticity.Cellpair.Projection
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import SpontaneousStochasticity.Cellpair.GeometricSum
import Homogenization.Sobolev.Foundations.DifferenceQuotient
import SpontaneousStochasticity.Gauge.Covariance
import Homogenization.Sobolev.W1p.ZeroExtensionGraph
import Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence.LocalizationBasicSplit

/-! # Gradient pairing bounds on the centered cube -/

public section

namespace SpontaneousStochasticity.Current

open Cellpair Cellprob Homogenization Homogenization.Book.Ch02 MeasureTheory Resolvent TopologicalSpace
open Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence
open scoped ENNReal

private theorem current_energy_readout {d : ℕ} {gamma : ℝ} {Q : Homogenization.TriadicCube d}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {r : ℝ // 0 < r}) (reverse : Bool)
    (v : H1Function (openCubeSet Q))
    (J : CurrentWithDivergence (⟨openCubeSet Q, isOpen_openCubeSet Q⟩ : Opens (Vec d))) :
    let sample := if reverse then killedNegateSample j else j
    let field : DoubledField d := ⟨v.grad, fun x i => J.1.1 x i⟩
    (currentEnergy hg sample nu v J).toReal =
      ∫ x in openCubeSet Q, doubledBlockPairingIntegrand (cubeDomain Q)
        (anchoredCellCoeff hg j (cubeDomain Q) nu reverse) field field x := by
  intro sample X
  let U := cubeDomain Q
  let a := anchoredCellCoeff hg j U nu reverse
  let f := doubledBlockPairingIntegrand U a X X
  have ha (x : Vec d) : (anchoredCellCoeff hg sample U nu false).toCoeffField x =
      a.toCoeffField x := by
    simp only [a, anchoredCellCoeff_apply, Bool.false_eq_true, ite_false]
    cases reverse
    · rfl
    · exact congrArg (nu.1 • (1 : Mat d) + ·) (killed_anchoredStream_negate hg j x)
  have he : currentEnergy hg sample nu v J = ∫⁻ x in openCubeSet Q, ENNReal.ofReal (f x) := by
    refine (currentEnergy_eq_cellpair_lintegral hg sample U nu v J).trans ?_
    apply lintegral_congr
    intro x
    change ENNReal.ofReal (blockVecDot (X.eval x)
      (blockMatVecMul (blockMatrixOfCoeff ((anchoredCellCoeff hg sample U nu false).toCoeffField x))
        (X.eval x))) = ENNReal.ofReal (f x)
    rw [ha]
    rfl
  have hJ : MemVectorL2 (openCubeSet Q) X.flux :=
    (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap.comp_memLp' (Lp.memLp J.1.1)
  have hi : IntegrableOn f (openCubeSet Q) volume :=
    integrableOn_doubledBlockPairingIntegrand a v.grad_memVectorL2 hJ v.grad_memVectorL2 hJ
  have hn : 0 ≤ᵐ[volume.restrict (openCubeSet Q)] f :=
    a.aeElliptic.mono fun x hx => blockMatrixOfCoeff_quadratic_nonneg hx (X.eval x)
  rw [he, integral_eq_lintegral_of_nonneg_ae hn hi.aestronglyMeasurable]

/-- The zero trace permits integration by parts against smooth tests
whose support meets the boundary of the cube. -/
theorem current_pair_weak_derivative {d : ℕ} {U : Set (Vec d)} (hU : MeasurableSet U)
    (v : H10Function U) (i : Fin d) {f : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    (∫ x in U, v.toH1Function.grad x i * f x) =
      -(∫ x in U, v.toH1Function.toFun x * fderiv ℝ f x (basisVec i)) := by
  have h := v.hasWeakGradientOn_univ_zeroExtension hU i f hf hs (Set.subset_univ _)
  rw [Measure.restrict_univ] at h
  have hv : (fun x => v.zeroExtension x * fderiv ℝ f x (basisVec i)) =
      U.indicator (fun x => v.toH1Function.toFun x * fderiv ℝ f x (basisVec i)) := by
    funext x
    by_cases hx : x ∈ U <;> simp [hx]
  have hg : (fun x => v.zeroExtensionGrad x i * f x) =
      U.indicator (fun x => v.toH1Function.grad x i * f x) := by
    funext x
    by_cases hx : x ∈ U <;> simp [hx]
  rw [hv, hg, integral_indicator hU, integral_indicator hU] at h
  rw [h, neg_neg]

end SpontaneousStochasticity.Current
