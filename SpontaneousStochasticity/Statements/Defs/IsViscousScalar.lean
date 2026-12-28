module

public import SpontaneousStochasticity.Statements.Defs.ScalarGradient
public import SpontaneousStochasticity.Statements.Defs.AnchoredStream
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MeasureTheory TopologicalSpace
open scoped Distributions NNReal

/-- A weak solution of the viscous scalar equation with square-integrable spatial gradient. -/
@[expose] noncomputable def IsViscousScalar {d : ℕ} {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (flow : OmegaReg d gamma)
    (nu : {v : ℝ // 0 < v})
    (theta0 : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))))
    (theta : ℝ≥0 → Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))))
    (grad : ScalarGradient d) : Prop :=
  Continuous theta ∧ theta 0 = theta0 ∧
  (∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
    HasWeakGradientOn Set.univ (⇑(theta t.toNNReal)) (fun x => WithLp.ofLp (grad.1 t x))) ∧
  ∀ (t : ℝ≥0) (phi : 𝓓((⊤ : Opens (Vec d)), ℝ)),
    (∫ x, theta t x * phi x) =
      (∫ x, theta0 x * phi x) -
        ∫ s in (0 : ℝ)..(t : ℝ), ∫ x,
          vecDot (matVecMul (nu.1 • (1 : Mat d) - anchoredStream hgamma flow x)
            (WithLp.ofLp (grad.1 s x))) (fun i => fderiv ℝ (⇑phi) x (basisVec i))

end SpontaneousStochasticity
