module

public import SpontaneousStochasticity.Viscous.Assembly.Law

/-! # Weak continuity of the viscous path law in its starting point -/

public section

namespace SpontaneousStochasticity.PathModulus

open Homogenization Set Viscous

/-- Weak continuity in the starting point at fixed positive viscosity. -/
theorem viscousPathLawFor_continuous {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {r : ℝ // 0 < r}) :
    Continuous (Viscous.livePathLawFor hd hg j nu) :=
  ((livePathLawFor_constructed hd hg).2 j).1.comp (continuous_const.prodMk continuous_id)

end SpontaneousStochasticity.PathModulus
