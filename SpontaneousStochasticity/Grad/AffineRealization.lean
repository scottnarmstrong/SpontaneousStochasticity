module

public import SpontaneousStochasticity.Grad.StationaryExistence
public import Homogenization.PDE.Harmonic
import SpontaneousStochasticity.Grad.GlobalPotential
import SpontaneousStochasticity.Tiling.CubeCoordinates
import Homogenization.Sobolev.H1.Algebra.H1Function

/-! # Harmonic realization of a stationary gradient

On the common exhaustion add the same affine function to the global
potential. The flux identity extends from smooth tests to zero-trace
Sobolev tests by the local square-integrability of the flux.
-/

public section

namespace SpontaneousStochasticity.Grad

open Homogenization Algsuperdiff.Frozen.Assumptions MeasureTheory

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- A stationary gradient has a single affine-plus-corrector potential,
which is weakly harmonic on every cube of the exhaustion on one event. -/
theorem ae_stationary_gradient_harmonic (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) (e : Vec d) (F : ShellGradientL2 P)
    (hF : IsShellStationaryGradient P (fun ω => ν • (1 : Mat d) + κ ω 0) e F) :
    ∀ᵐ ω ∂P.toMeasure, ∃ u : Vec d → ℝ, ∀ M : ℕ+,
      let U : Set (Vec d) := triadicCube d M
      let g := fun x => e + (shellRealization F ω x).toVec
      MemScalarL2 U u ∧ GradMemL2On U g ∧ HasWeakGradientOn U u g ∧
        IsAHarmonicGradient (fun x => ν • (1 : Mat d) + κ ω x) U g := by
  let G (ω : ShellSequence d) := HilbertVec.ofVec e + F ω
  have hG : StronglyMeasurable G := stronglyMeasurable_const.add (Lp.stronglyMeasurable F)
  have hG₂ : MemLp G 2 P.toMeasure :=
    (memLp_const (HilbertVec.ofVec e)).add (Lp.memLp F)
  filter_upwards [ae_global_potential_of_mem_shellPotentialSpace hP hF.1,
    ae_stationary_gradient_flux_divergence_free hP hκ ν e F hF,
    ae_memLp_two_shellSkewFlux hP hκ ν hG.measurable hG₂] with ω hw hdiv hΦ
  obtain ⟨w, hw⟩ := hw
  refine ⟨fun x => vecDot e x + w x, fun M => ?_⟩
  let U : Set (Vec d) := triadicCube d M
  let g := fun x => e + (shellRealization F ω x).toVec
  have hU : IsOpenBoundedConvexDomain U := by
    rw [show U = (triadicCube d M : Set (Vec d)) from rfl,
      ← Tiling.tiling_cubeDomain_origin_eq_triadicCube d M, Homogenization.Book.Ch02.cubeDomain_coe]
    exact isOpenBoundedConvexDomain_openCubeSet _
  let : IsFiniteMeasure (volumeMeasureOn U) := hU.isFiniteMeasure_restrict_volume
  let v : H1Function U := ⟨w, fun x => (shellRealization F ω x).toVec, (hw M).1, (hw M).2.1, (hw M).2.2⟩
  let a := H1Function.affineOnIsSobolevRegularDomain hU.isSobolevRegularDomain e
  let z := a + v
  have hz : z.toFun = fun x => vecDot e x + w x := by
    funext x
    change a x + w x = _
    rw [H1Function.affineOnIsSobolevRegularDomain_apply]
    rfl
  have hzg : z.grad = g := by
    funext x
    change a.grad x + (shellRealization F ω x).toVec = g x
    rw [H1Function.affineOnIsSobolevRegularDomain_grad]
  have hflux : (fun x => matVecMul (ν • (1 : Mat d) + κ ω x) (g x)) =
      fun x => (shellRealization (shellSkewFlux ν κ G) ω x).toVec := by
    funext x
    rw [show (shellRealization (shellSkewFlux ν κ G) ω x).toVec =
      (shellSkewFlux ν κ G (ShellField.translateSequence x ω)).toVec from rfl, shellSkewFlux_toVec]
    rw [show κ (ShellField.translateSequence x ω) 0 = κ ω x by
      simpa only [zero_add] using hκ.2.2.2.1 x ω (0 : Vec d)]
    rfl
  change MemScalarL2 U _ ∧ GradMemL2On U g ∧ HasWeakGradientOn U _ g ∧ _
  refine ⟨hz ▸ z.memL2, hzg ▸ z.gradMemL2, hz ▸ hzg ▸ z.hasWeakGradient,
    ⟨z, hzg⟩, ?_⟩
  rw [hflux]
  have hL : MemVectorL2 U (fun x => (shellRealization (shellSkewFlux ν κ G) ω x).toVec) :=
    (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap.comp_memLp' (hΦ M)
  exact IsSolenoidalOn.of_test_of_contDiff_of_memVectorL2 hL hU.isOpen (hdiv M)

end SpontaneousStochasticity.Grad
