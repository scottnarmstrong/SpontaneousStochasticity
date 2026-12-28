module

import SpontaneousStochasticity.Proofs.AnchoredStreamConvergence
public import SpontaneousStochasticity.Statements.Defs.AnchoredStream
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! # Local uniform convergence of the two stream series -/

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Filter Homogenization
open scoped BigOperators Matrix.Norms.Elementwise

/-- Proposition 3.2: the two series which define the anchored stream matrix converge uniformly on
bounded sets. -/
theorem anchoredStream_tendstoLocallyUniformly {d : ℕ} {gamma : ℝ}
    (_hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma) :
    TendstoLocallyUniformly
      (fun N : ℕ => fun x : Vec d => ∑ m ∈ Finset.range N, j.1 (- (m : ℤ)) x)
      (fun x : Vec d => ∑' m : ℕ, j.1 (- (m : ℤ)) x) atTop ∧
    TendstoLocallyUniformly
      (fun N : ℕ => fun x : Vec d =>
        ∑ m ∈ Finset.range N, (j.1 ((m : ℤ) + 1) x - j.1 ((m : ℤ) + 1) 0))
      (fun x : Vec d => ∑' m : ℕ, (j.1 ((m : ℤ) + 1) x - j.1 ((m : ℤ) + 1) 0)) atTop :=
  by exact SpontaneousStochasticity.Proofs.anchoredStream_tendstoLocallyUniformly _hgamma j

end SpontaneousStochasticity
