module

public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import SpontaneousStochasticity.Newton.Kernel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # The Newtonian field of a load on an open cube -/

public section

open Homogenization MeasureTheory WithLp

namespace SpontaneousStochasticity.Newton

noncomputable section

/-- The Newtonian divergence lift of a scalar load on the open cube with center `z`
and side `a`. The output uses the Euclidean vector norm. -/
@[expose] def newtonField {d : ℕ} (z : Vec d) (a : ℝ) (b : Vec d → ℝ) (x : Vec d) :
    EuclideanSpace ℝ (Fin d) :=
  ∫ y in openCube z a, b y • newtonKernel (toLp 2 (x - y))

/-- The convolution formula, with the unit-sphere area factored outside the integral. -/
theorem newton_field_eq_integral {d : ℕ} (z : Vec d) (a : ℝ) (b : Vec d → ℝ) (x : Vec d) :
    newtonField z a b x = (newtonSphereArea d)⁻¹ •
      ∫ y in openCube z a, (b y / ‖toLp 2 (x - y)‖ ^ d) • toLp 2 (x - y) := by
  rw [newtonField, ← integral_smul]
  congr 1
  funext y
  simp only [newtonKernel, smul_smul, div_eq_mul_inv]
  rw [← mul_assoc, mul_comm (b y), mul_assoc]

end

end SpontaneousStochasticity.Newton
