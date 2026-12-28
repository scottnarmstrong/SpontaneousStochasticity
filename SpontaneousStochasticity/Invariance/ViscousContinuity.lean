module

public import SpontaneousStochasticity.Viscous.Assembly.Law

/-! # Weak continuity of the canonical viscous path laws in the start -/

public section

namespace SpontaneousStochasticity.Invariance

open Homogenization Set Viscous

/-- Weak continuity in the starting point at fixed positive viscosity. -/
theorem diss_viscous_pathLaw_continuous {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : Ioi (0 : ℝ)) : Continuous (livePathLawFor hd hg j nu) :=
  ((livePathLawFor_constructed hd hg).2 j).1.comp (continuous_const.prodMk continuous_id)

end SpontaneousStochasticity.Invariance
