module

public import SpontaneousStochasticity.Resolvent.Killed.Operator
public import SpontaneousStochasticity.Statements.Defs.EffectiveDiffusivity
import Homogenization.Deterministic.HomogenizationBlackBoxes.Duality

/-!
# Scalar Dirichlet resolvents on cubes

The constant-coefficient resolvent uses the same zero-trace Sobolev space
as the viscous resolvent. The weak equation characterizes it at every
nonnegative discount.
-/

public section

namespace SpontaneousStochasticity.Brown

open DivergenceFormProcess.Form Homogenization MeasureTheory Resolvent
open ZeroTraceSobolev

variable {d : ℕ}

/-- Ellipticity of a positive scalar multiple of the identity. -/
theorem brownianScalar_elliptic {Q : Set (Vec d)} (hQ : MeasurableSet Q)
    {sigma : ℝ} (hsigma : 0 < sigma) :
    IsEllipticFieldOn sigma sigma Q (fun _ => sigma • (1 : Mat d)) :=
  isEllipticFieldOn_constantCoeffField hQ (isEllipticMatrix_scalarMatrix hsigma)

variable [NeZero d]

/-- The zero-Dirichlet solution operator for `λ - σ Δ` on an open cube. -/
@[expose] noncomputable def brownianDirichlet (z : Vec d) (r : ℝ)
    (sigma : Set.Ioi (0 : ℝ)) {lam : ℝ} (hlam : 0 ≤ lam) :
    ScalarL2 (openCube z r) →L[ℝ] ZeroTraceSobolev (openCube z r) :=
  killedResolventLinear (killed_openCube_domain z r) sigma.property hlam
    (brownianScalar_elliptic (killed_openCube_domain z r).isOpen.measurableSet sigma.property)

/-- The weak equation and zero-trace condition determine the scalar resolvent. -/
theorem brownianDirichlet_weak_iff (z : Vec d) (r : ℝ) (sigma : Set.Ioi (0 : ℝ))
    {lam : ℝ} (hlam : 0 ≤ lam) (f : ScalarL2 (openCube z r))
    (u : ZeroTraceSobolev (openCube z r)) :
    IsAlphaShiftedWeakSolution (fun _ => sigma.1 • (1 : Mat d)) (openCube z r) lam f u ↔
      u = brownianDirichlet z r sigma hlam f :=
  killedResolventLinear_weak_iff _ _ _ _ _ _

/-- The constant-coefficient resolvent at the effective diffusivity of scale `m`. -/
@[expose] noncomputable def homogenizedDirichlet {gamma cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (m : ℤ) (nu : Set.Ioi (0 : ℝ)) {lam : ℝ} (hlam : 0 ≤ lam) :
    ScalarL2 (openCube (0 : Vec d) ((3 : ℝ) ^ m)) →L[ℝ]
      ZeroTraceSobolev (openCube (0 : Vec d) ((3 : ℝ) ^ m)) :=
  brownianDirichlet 0 ((3 : ℝ) ^ m) (effectiveDiffusivity P hP m nu) hlam

/-- Weak characterization of the homogenized zero-Dirichlet solution. -/
theorem homogenizedDirichlet_weak_iff {gamma cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (m : ℤ) (nu : Set.Ioi (0 : ℝ)) {lam : ℝ} (hlam : 0 ≤ lam)
    (f : ScalarL2 (openCube (0 : Vec d) ((3 : ℝ) ^ m)))
    (u : ZeroTraceSobolev (openCube (0 : Vec d) ((3 : ℝ) ^ m))) :
    IsAlphaShiftedWeakSolution
      (fun _ => (effectiveDiffusivity P hP m nu).1 • (1 : Mat d))
      (openCube (0 : Vec d) ((3 : ℝ) ^ m)) lam f u ↔
      u = homogenizedDirichlet P hP m nu hlam f :=
  brownianDirichlet_weak_iff _ _ _ _ _ _

end SpontaneousStochasticity.Brown
