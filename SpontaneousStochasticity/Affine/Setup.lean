module

public import SpontaneousStochasticity.Affine.Dirichlet
public import Algsuperdiff.Section4.Support.AffineExcess
import Algsuperdiff.Section4.Provider.ExcessDecay.SandwichNondegeneracyAttainment

/-!
# Affine Dirichlet values and excess on cubes

The Dirichlet potential is specified as an `L²` class. The excess uses the
normalized `L²` distance and the inverse triadic side length.
-/

public section

namespace SpontaneousStochasticity.Affine

open Homogenization MeasureTheory
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open DivergenceFormProcess.Form ZeroTraceSobolev

variable {d : ℕ} [NeZero d] {a : CoeffField d} {nu upper : ℝ}
  {z : Vec d} {r : ℝ}

private noncomputable def affineBoundary (z : Vec d) (r : ℝ) (e : Vec d) :
    H1Function (openCube z r) :=
  let hQ := Resolvent.killed_openCube_domain z r
  letI : IsFiniteMeasure (volumeMeasureOn (openCube z r)) :=
    hQ.isFiniteMeasure_restrict_volume
  H1Function.affineOnIsSobolevRegularDomain hQ.isSobolevRegularDomain e

/-- The `L²` class of the harmonic potential with boundary value `e · x`. -/
noncomputable def affineDirichletValue (hnu : 0 < nu)
    (ha : IsEllipticFieldOn nu upper (openCube z r) a) (e : Vec d) :
    ScalarL2 (openCube z r) :=
  let h := affineBoundary z r e
  h.toScalarL2 + toL2 (Resolvent.killedLoadSolution (Resolvent.killed_openCube_domain z r)
    hnu (le_refl 0) ha (0, toHilbertVectorL2OfVecField
      (memVectorL2_matVecMul_of_isEllipticFieldOn ha h.grad_memVectorL2)))

/-- The class has an `H¹` representative obtained by adding the zero-trace
correction to the affine datum. -/
theorem affine_dirichlet_value_has_lift (hnu : 0 < nu)
    (ha : IsEllipticFieldOn nu upper (openCube z r) a) (e : Vec d) :
    let Q := openCube z r
    ∃ (h u : H1Function Q),
      (∀ x, h.toFun x = vecDot e x) ∧ (∀ x, h.grad x = e) ∧
      HasZeroTraceDifferenceOn Q u h ∧ IsDivFormWeakSolutionOn a Q u 0 ∧
      u.toScalarL2 = affineDirichletValue hnu ha e := by
  let : IsFiniteMeasure (volumeMeasureOn (openCube z r)) :=
    (Resolvent.killed_openCube_domain z r).isFiniteMeasure_restrict_volume
  let h := affineBoundary z r e
  obtain ⟨w, hw, htrace, hweak⟩ := exists_affine_dirichlet_lift hnu ha e
  refine ⟨h, h + w.toH1Function, ?_, ?_, htrace, hweak, ?_⟩
  · intro x
    exact H1Function.affineOnIsSobolevRegularDomain_apply
      (Resolvent.killed_openCube_domain z r).isSobolevRegularDomain e x
  · intro x
    exact H1Function.affineOnIsSobolevRegularDomain_grad
      (Resolvent.killed_openCube_domain z r).isSobolevRegularDomain e x
  · rw [H1Function.toScalarL2_add, ← toL2_ofH10Function, affineDirichletValue]
    exact congrArg (fun w₀ => h.toScalarL2 + toL2 w₀) hw

omit [NeZero d] in
/-- On every translated triadic cube the normalized affine excess is attained
by an affine function with some intercept and slope. -/
theorem exists_affine_excess_minimizer (z : Vec d) (j : ℤ)
    (u : H1Function (openCube z ((3 : ℝ) ^ j))) :
    let Q := openCube z ((3 : ℝ) ^ j)
    ∃ c g, IsAffineMinimizer Q u.toFun c g ∧
      affineExcessScaled j Q u.toFun = (3 : ℝ) ^ (-j) *
        normalizedL2On Q (fun x => u.toFun x - affineEval c g x) := by
  let r : ℝ := (3 : ℝ) ^ j
  let Q := openCube z r
  have hr : 0 < r := zpow_pos (by norm_num) _
  have hQ : Q = axisCube (fun i => z i - r / 2) r := by
    unfold Q openCube axisCube
    congr 1
    funext i
    congr 1
    ring
  obtain ⟨c, g, hmin⟩ := exists_isAffineMinimizer_of_axisCubeSandwich hr hr
    (Resolvent.killed_openCube_domain z r).isOpen.measurableSet hQ.ge hQ.le u.toFun u.memL2
  exact ⟨c, g, hmin, congrArg ((3 : ℝ) ^ (-j) * ·) hmin.symm⟩

end SpontaneousStochasticity.Affine
