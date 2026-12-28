module

public import SpontaneousStochasticity.Statements.Defs.AnchoredStream
public import SpontaneousStochasticity.Statements.Defs.IsStrongMarkovPathFamily
public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolution
public import MarkovProcess.Lifetime.ExitTime

/-! # The killed resolvent characterization of the viscous laws -/

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open DivergenceFormProcess.Form Homogenization MarkovProcess MeasureTheory
open scoped BoundedContinuousFunction ENNReal Matrix.Norms.Elementwise

/-- The uniqueness condition for the viscous family: the PDE resolvents on every
bounded open cube are its killed occupation resolvents. -/
@[expose] noncomputable def IsViscousPathFamily {d : ℕ} {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {v : ℝ // 0 < v}) (L : Vec d → PathLaw d) : Prop := by
  classical
  exact
    (∃ K : SubMarkovKernelSemigroup (Vec d), IsStrongMarkovPathFamily L K) ∧
    ∀ (z : Vec d) (r : ℝ), 0 < r →
      let Q := openCube z r
      (∀ x ∈ Q, (∫⁻ w, ContinuousPath.exitTime Q w ∂(L x).toMeasure) < ⊤) ∧
      ∀ (lam : ℝ), 0 ≤ lam → ∀ f : Q →ᵇ ℝ,
        ∃ (u : H10Function Q) (v : C(closure Q, ℝ)),
          (∀ x : closure Q, (x : Vec d) ∉ Q → v x = 0) ∧
          (∀ᵐ x ∂volume.restrict Q,
            ∀ hx : x ∈ closure Q, u.toH1Function.toFun x = v ⟨x, hx⟩) ∧
          IsScalarForcedWeakSolution
            (fun x => (nu.1 • (1 : Mat d)) + anchoredStream hgamma j x) Q
            (fun x => (if hx : x ∈ Q then f ⟨x, hx⟩ else 0) -
              lam * u.toH1Function.toFun x) u.toH1Function ∧
          ∀ (x : Vec d) (hx : x ∈ Q),
            v ⟨x, subset_closure hx⟩ =
              ∫ w, (∫ t in {t : ℝ | 0 ≤ t ∧
                      ENNReal.ofReal t < ContinuousPath.exitTime Q w},
                    Real.exp (-lam * t) *
                      (if ht : w (Real.toNNReal t) ∈ Q
                        then f ⟨w (Real.toNNReal t), ht⟩ else 0)) ∂(L x).toMeasure

end SpontaneousStochasticity
