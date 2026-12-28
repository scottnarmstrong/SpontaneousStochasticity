module

public import SpontaneousStochasticity.PathResults.Interfaces.CubeEstimates
public import SpontaneousStochasticity.Interfaces.Energyform

/-! # Comparison of weak solutions, containment and weighted energy on open cubes -/

public section

namespace SpontaneousStochasticity.PathResults

open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open DivergenceFormProcess.Form Homogenization Homogenization.Book.Ch02
open MeasureTheory Set Filter
open scoped ENNReal Topology Matrix.Norms.Elementwise

noncomputable section

variable {d : ℕ}

/-- The weighted dissipation and the forcing expression of Lemma 8.6. -/
@[expose] def weightedFormula (Q : Set (Vec d)) (ν : ℝ) (w η f u : Vec d → ℝ)
    (D : Vec d → Vec d) (killed : Bool) : Prop :=
  let energy := fun x => w x * ν * vecNormSq (D x)
  let source := fun x => f x * u x * w x
  let mass := fun x => η x * u x ^ 2
  IntegrableOn energy Q ∧ IntegrableOn source Q ∧ IntegrableOn mass Q ∧
    let a := 2 * ∫ x in Q, energy x
    let b := 2 * (∫ x in Q, source x) - ∫ x in Q, mass x
    if killed then a = b else b ≤ a

/-- Lemma 8.6. The weight is killed on the same cube and uses twice the
discount and the opposite sign. The formulas hold for every solution, and solutions
exist. The whole-space solution has arbitrary trace. -/
@[expose] def weightedEnergyStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (γ : ℝ) (hg : 0 < γ ∧ γ ≤ 1/32) (j : OmegaReg d γ)
    (ν : Ioi (0 : ℝ)) (lam : ℝ), 0 < lam → ∀ (z : Vec d) (r : ℝ), 0 < r →
    let Q := openCube z r
    let k := anchoredStream hg j
    ∀ η : Vec d → ℝ, MemLp η ∞ (volume.restrict Q) →
      (∀ᵐ x ∂volume.restrict Q, 0 ≤ η x) →
      ∃ w, represents Q ν (2 * lam) (-k) η w ∧
        (∀ f : ScalarL2 Q,
          let solution := fun v : H10Function Q =>
            IsScalarForcedWeakSolution (fun x => ν.1 • (1 : Mat d) + k x) Q
              (fun x => f x - lam * v.toH1Function.toFun x) v.toH1Function
          (∃ v, solution v) ∧ ∀ v, solution v →
            weightedFormula Q ν w η f v.toH1Function.toFun v.toH1Function.grad true) ∧
        ∀ f : ScalarL2 (univ : Set (Vec d)),
          let solution := Interfaces.Energyform.isWholeSpaceWeakResolvent hg j ν lam f
          (∃ p, solution p) ∧ ∀ p, solution p →
            weightedFormula Q ν w η f p.1 (fun x => WithLp.ofLp (p.2 x)) false

end

end SpontaneousStochasticity.PathResults
