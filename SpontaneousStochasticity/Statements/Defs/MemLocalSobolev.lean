module

public import SpontaneousStochasticity.Statements.Defs.HasSobolevNormLE
public import Mathlib.Analysis.Distribution.TestFunction

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization TopologicalSpace
open scoped Distributions

/-- Local Bessel-potential membership, by multiplication with every smooth
cutoff compactly supported in the open set. -/
@[expose] noncomputable def MemLocalSobolev {d : ℕ}
    (s : ℝ) (U : Opens (Vec d)) (u : Vec d → ℝ) : Prop :=
  ∀ zeta : 𝓓(U, ℝ), ∃ C : ℝ, HasSobolevNormLE s (fun x => zeta x * u x) C

end SpontaneousStochasticity
