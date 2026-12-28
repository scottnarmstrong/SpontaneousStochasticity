module

public import SpontaneousStochasticity.Statements.Defs.CurrentResidual
public import SpontaneousStochasticity.Statements.Defs.DirichletTrial

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Filter Homogenization MeasureTheory TopologicalSpace
open scoped ENNReal Topology

/-- The relaxed product of the gradient and residual norms. The empty
infimum is infinity. -/
@[expose] noncomputable def currentRelaxation {d : ℕ} {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    {Q : Opens (Vec d)}
    (u w : Lp ℝ 2 (volume.restrict (Q : Set (Vec d)))) : ℝ≥0∞ :=
  let mu := volume.restrict (Q : Set (Vec d))
  sInf {a | ∃ trial : ℕ → DirichletTrial Q,
    Tendsto (fun n => eLpNorm (fun x => (trial n).1.toH1Function.toFun x - u x) 2 mu)
      atTop (𝓝 0) ∧
    Tendsto (fun n => (trial n).2.1.2) atTop (𝓝 w) ∧
    Tendsto (fun n => eLpNorm (currentResidual hgamma j (trial n).1.toH1Function (trial n).2) 2 mu) atTop (𝓝 0) ∧
    a = liminf (fun n =>
      eLpNorm (fun x => WithLp.toLp 2 ((trial n).1.toH1Function.grad x)) 2 mu *
        eLpNorm (currentResidual hgamma j (trial n).1.toH1Function (trial n).2) 2 mu) atTop}

end SpontaneousStochasticity
