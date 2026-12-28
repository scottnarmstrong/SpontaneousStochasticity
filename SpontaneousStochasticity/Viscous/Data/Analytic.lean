module

public import SpontaneousStochasticity.Statements.Defs.AnchoredStream
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.Minimal
import SpontaneousStochasticity.Viscous.Data.Series
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewAlgebra

/-! # The whole-space analytic coefficient at positive viscosity -/

public section

namespace SpontaneousStochasticity.Viscous

open Homogenization DivergenceFormProcess.Form
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} [NeZero d] {gamma : ℝ} (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
  (j : OmegaReg d gamma) (nu : {v : ℝ // 0 < v}) (hd : 2 ≤ d)

/-- The whole-space coefficient with molecular diffusion and the anchored stream. -/
@[expose] noncomputable def viscousAnalyticData : WholeSpaceAnalyticData d where
  a := fun x => nu.1 • (1 : Mat d) + anchoredStream hgamma j x
  nu := nu.1
  hnu := nu.2
  hsymm := by
    intro x
    exact DivergenceFormProcess.Decay.symmPart_scalar_add_skew rfl
      (anchoredStream_skew hgamma j x)
  hskewContinuous := by
    simpa only [add_sub_cancel_left] using (anchoredStream_continuous hgamma j).continuousOn
  hd := hd
  hameas := by exact (continuous_const.add (anchoredStream_continuous hgamma j)).measurable

theorem viscousAnalyticData_a (x : Vec d) :
    (viscousAnalyticData hgamma j nu hd).a x = nu.1 • (1 : Mat d) + anchoredStream hgamma j x :=
  rfl

theorem viscousAnalyticData_nu :
    (viscousAnalyticData hgamma j nu hd).nu = nu.1 :=
  rfl

end SpontaneousStochasticity.Viscous
