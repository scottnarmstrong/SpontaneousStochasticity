module

public import SpontaneousStochasticity.Statements.Defs.CurrentEnergy
public import SpontaneousStochasticity.Statements.Defs.DirichletTrial

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Filter Homogenization MeasureTheory TopologicalSpace
open scoped ENNReal Topology

/-- Positive viscosities tending to zero, bounded trial energy, and weak
convergence of potentials and sources to the displayed (L^2) pair. -/
@[expose] noncomputable def IsBoundedEnergyTrialSequence {d : ℕ} {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    {Q : Opens (Vec d)}
    (u w : Lp ℝ 2 (volume.restrict (Q : Set (Vec d))))
    (nu : ℕ → {v : ℝ // 0 < v}) (trial : ℕ → DirichletTrial Q) : Prop :=
  Tendsto (fun n => (nu n).1) atTop (𝓝 0) ∧
  (⨆ n, currentEnergy hgamma j (nu n) (trial n).1.toH1Function (trial n).2) < ⊤ ∧
  ∀ f : Lp ℝ 2 (volume.restrict (Q : Set (Vec d))),
    Tendsto (fun n => ∫ x in (Q : Set (Vec d)),
      (trial n).1.toH1Function.toFun x * f x) atTop
      (𝓝 (∫ x in (Q : Set (Vec d)), u x * f x)) ∧
    Tendsto (fun n => ∫ x in (Q : Set (Vec d)), (trial n).2.1.2 x * f x) atTop
      (𝓝 (∫ x in (Q : Set (Vec d)), w x * f x))

end SpontaneousStochasticity
