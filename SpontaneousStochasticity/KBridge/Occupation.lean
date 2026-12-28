module

public import SpontaneousStochasticity.Resolvent.Killed.Representative
public import SpontaneousStochasticity.Viscous.Exist.Representative
public import SpontaneousStochasticity.Viscous.Exist.Occupation
public import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
import SpontaneousStochasticity.Viscous.Tests.Cube
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationGreen

/-!
# The killed resolvent and viscous occupation

The continuous Dirichlet representatives agree by uniqueness of the weak
solution on the zero-trace Sobolev space. The viscous occupation identity then
gives the representation of the killed resolvent for any characterized family.
-/

public section

namespace SpontaneousStochasticity.KBridge

open DivergenceFormProcess.Form Homogenization MarkovProcess MeasureTheory Set
open Resolvent Viscous ZeroTraceSobolev
open scoped BoundedContinuousFunction ENNReal

variable {d : ℕ} {gamma : ℝ}

/-- The viscous representative restricts to the continuous killed resolvent on the closed cube. -/
theorem viscousCubeRep_eq_killedResolventRep (hd : 2 ≤ d)
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma) (nu : {v : ℝ // 0 < v})
    (z : Vec d) {r : ℝ} (hr : 0 < r) {lam : ℝ} (hlam : 0 ≤ lam)
    (F : Vec d → ℝ) (hF : Measurable F) {D : ℝ} (hFD : ∀ y, |F y| ≤ D)
    (f : ScalarL2 (openCube z r)) (hfF : (f : Vec d → ℝ) =ᵐ[volume.restrict (openCube z r)] F)
    (hf : MemLp f ∞ (volume.restrict (openCube z r))) (x : closure (openCube z r)) :
    letI : NeZero d := ⟨by omega⟩
    viscousCubeRep hgamma j nu hd z hr lam hlam F hF hFD x =
      killedResolventRep hd hgamma j z hr nu.2 hlam f hf x := by
  let : NeZero d := ⟨by omega⟩
  let Q := openCube z r
  let v := viscousCubeRep hgamma j nu hd z hr lam hlam F hF hFD
  obtain ⟨hv₀, u, hu, hweak⟩ := viscousCubeRep_spec hgamma j nu hd z hr lam hlam F hF hFD
  have hclass : ofH10Function u = killedResolvent hgamma j z r nu.2 hlam f := by
    apply killedResolvent_eq_of_weak_lift
    rw [← funext (viscousAnalyticData_a hgamma j nu hd)]
    exact hweak.congr_datum
      (hfF.mono fun y hy => congrArg (fun t => t - lam * u.toH1Function.toFun y) hy)
  have hrep : v.restrict (closure Q) = killedResolventRep hd hgamma j z hr nu.2 hlam f hf := by
    apply (killedResolventRep_spec hd hgamma j z hr nu.2 hlam f hf _).1
    refine ⟨fun y hy => hv₀ y hy, ?_⟩
    rw [← hclass, toL2_ofH10Function]
    filter_upwards [u.toH1Function.coeFn_toScalarL2, hu] with y hval hyv hy
    exact hval.trans hyv
  exact DFunLike.congr_fun hrep x

/-- The killed resolvent equals the discounted occupation for every viscous path
family with the characterization. -/
theorem killedResolventRep_eq_occupation (hd : 2 ≤ d)
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma) (nu : {v : ℝ // 0 < v})
    {L : Vec d → PathLaw d} (hL : IsViscousPathFamily hgamma j nu L)
    (z : Vec d) {r : ℝ} (hr : 0 < r) {lam : ℝ} (hlam : 0 ≤ lam) (g : openCube z r →ᵇ ℝ)
    (f : ScalarL2 (openCube z r))
    (hfg : (f : Vec d → ℝ) =ᵐ[volume.restrict (openCube z r)] extendCubeDatum (openCube z r) g)
    (hf : MemLp f ∞ (volume.restrict (openCube z r))) {x : Vec d} (hx : x ∈ openCube z r) :
    letI : NeZero d := ⟨by omega⟩
    killedResolventRep hd hgamma j z hr nu.2 hlam f hf ⟨x, subset_closure hx⟩ =
      ∫ w, cubeOccupation (openCube z r) lam g w ∂(L x).toMeasure := by
  let : NeZero d := ⟨by omega⟩
  have hrep := viscousCubeRep_eq_killedResolventRep hd hgamma j nu z hr hlam
    (extendCubeDatum (openCube z r) g) (measurable_extendCubeDatum z r g)
    (abs_extendCubeDatum_le_norm z r g) f hfg hf ⟨x, subset_closure hx⟩
  exact hrep.symm.trans (viscousCubeRep_eq_competitor_occupation hd hL z hr lam hlam g hx)

end SpontaneousStochasticity.KBridge
