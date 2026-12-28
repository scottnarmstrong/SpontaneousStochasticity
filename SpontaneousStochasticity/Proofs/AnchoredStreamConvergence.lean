module

public import SpontaneousStochasticity.Statements.Defs.AnchoredStream
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import SpontaneousStochasticity.Deductions.Results.Stream

/-! # Local uniform convergence of the two stream series -/

public section

namespace SpontaneousStochasticity.Proofs

open Filter Homogenization
open scoped BigOperators Matrix.Norms.Elementwise

/-- Each of the two series defining the anchored stream converges locally uniformly. -/
theorem anchoredStream_tendstoLocallyUniformly {d : ℕ} {gamma : ℝ}
    (_hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma) :
    TendstoLocallyUniformly
      (fun N : ℕ => fun x : Vec d => ∑ m ∈ Finset.range N, j.1 (- (m : ℤ)) x)
      (fun x : Vec d => ∑' m : ℕ, j.1 (- (m : ℤ)) x) atTop ∧
    TendstoLocallyUniformly
      (fun N : ℕ => fun x : Vec d =>
        ∑ m ∈ Finset.range N, (j.1 ((m : ℤ) + 1) x - j.1 ((m : ℤ) + 1) 0))
      (fun x : Vec d => ∑' m : ℕ, (j.1 ((m : ℤ) + 1) x - j.1 ((m : ℤ) + 1) 0)) atTop :=
  SpontaneousStochasticity.Deductions.Results.anchoredStream_tendstoLocallyUniformly _hgamma j

end SpontaneousStochasticity.Proofs
