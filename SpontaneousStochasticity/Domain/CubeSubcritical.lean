module

public import SpontaneousStochasticity.Interfaces.Oplimit
public import SpontaneousStochasticity.Domain.ViscousCurrent
import SpontaneousStochasticity.Domain.WeakGradientLimit
import SpontaneousStochasticity.Domain.ZeroExtension
import SpontaneousStochasticity.Cellpair.Projection
import SpontaneousStochasticity.Resolvent.Killed.Stream
import SpontaneousStochasticity.Fractional.BesselNorm

/-! # Subcritical bounds across the Dirichlet cube boundary -/

public section

namespace SpontaneousStochasticity.Domain

open CurrentOperatorLimit Filter Homogenization LineDeriv MeasureTheory TemperedDistribution TopologicalSpace
open Interfaces.Closed Interfaces.Domain Interfaces.Killedgraph Interfaces.Oplimit
open scoped ENNReal SchwartzMap Topology

local notation "E" d => EuclideanSpace ℝ (Fin d)
local notation "L²" d => Lp ℂ 2 (volume : Measure (E d))

/-- Lowering the Bessel order preserves a representative bound. -/
theorem domain_lower_bessel_gradient {d : ℕ} {a b : ℝ} (hab : a ≤ b)
    {D : 𝓢'(E d, ℂ)} {v : L² d} (hv : besselPotential (E d) ℂ b D = Lp.toTemperedDistribution v) :
    ∃ V : L² d, besselPotential (E d) ℂ a D = Lp.toTemperedDistribution V ∧ ‖V‖ ≤ ‖v‖ := by
  obtain ⟨V, hV, hnorm⟩ :=
    (Fractional.exists_besselPotential_eq_lp_norm_le_iff (a - b) v (norm_nonneg v)).2 (by
      calc
        _ ≤ ∫⁻ x, ‖(FourierTransform.fourier v) x‖ₑ ^ (2 : ℕ) := by
          apply lintegral_mono
          intro x
          exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2
            (Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (sq_nonneg _))
              (sub_nonpos.mpr hab)))
        _ = _ := by
          rw [Fractional.lintegral_enorm_sq_eq_eLpNorm_sq _ _ (Lp.aestronglyMeasurable _),
            ← Lp.enorm_def, ← ofReal_norm, Lp.norm_fourier_eq])
  refine ⟨V, ?_, hnorm⟩
  rw [← hV, ← hv, besselPotential_besselPotential_apply, add_sub_cancel]

end SpontaneousStochasticity.Domain
