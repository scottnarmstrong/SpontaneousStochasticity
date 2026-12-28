module

public import SpontaneousStochasticity.Statements.Defs.TriadicCube
public import Homogenization.Sobolev.H1.BasicLemmas
import Homogenization.Sobolev.W1p.ZeroExtensionGraph

/-!
# Restriction and zero extension on cubes

The zero-extension identities use the supported smooth approximation in the
CoarseGraining zero-trace carrier.
-/

public section

namespace SpontaneousStochasticity.Trace

open Homogenization MeasureTheory

variable {d : ℕ}

theorem isOpen_trace_openCube (z : Vec d) (r : ℝ) : IsOpen (openCube z r) :=
  isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo

/-- Restrict an `H¹` function to an open cube, keeping its value and gradient
representatives. -/
theorem exists_trace_openCube_restriction {U : Set (Vec d)} (u : H1Function U)
    {z : Vec d} {r : ℝ} (hQ : openCube z r ⊆ U) :
    ∃ v : H1Function (openCube z r), v.toFun = u.toFun ∧ v.grad = u.grad :=
  ⟨u.restrict (isOpen_trace_openCube z r) hQ, rfl, rfl⟩

/-- The extension of a cube Dirichlet function by zero has weak gradient
equal to the extension of its cube gradient by zero. -/
theorem exists_trace_openCube_zeroExtension {z : Vec d} {r : ℝ}
    (u : H10Function (openCube z r)) :
    ∃ v : H1Function (Set.univ : Set (Vec d)),
      v.toFun = (openCube z r).indicator u.toH1Function.toFun ∧
      v.grad = (openCube z r).indicator u.toH1Function.grad :=
  ⟨(u.extendByZeroToOpenSuperset (isOpen_trace_openCube z r).measurableSet
    isOpen_univ (Set.subset_univ _)).toH1Function, rfl, rfl⟩

/-- The zero-extension formula on the triadic Dirichlet domain. -/
theorem exists_trace_triadicCube_zeroExtension {M : ℕ+}
    (u : H10Function (triadicCube d M : Set (Vec d))) :
    ∃ v : H1Function (Set.univ : Set (Vec d)),
      v.toFun = (triadicCube d M : Set (Vec d)).indicator u.toH1Function.toFun ∧
      v.grad = (triadicCube d M : Set (Vec d)).indicator u.toH1Function.grad :=
  exists_trace_openCube_zeroExtension u

end SpontaneousStochasticity.Trace
