module

public import SpontaneousStochasticity.UniformRates.Interfaces.Closed
import SpontaneousStochasticity.UniformRates.Interpolation.FiniteMeasure
import SpontaneousStochasticity.Resolvent.Killed.Variational

/-! # The L² estimate from the two signed L∞ bounds on a cube -/

namespace SpontaneousStochasticity.UniformRates

open Homogenization MeasureTheory Resolvent
open DivergenceFormProcess.Form
open scoped ENNReal

namespace Interpolation

private theorem ae_bound {d : ℕ} {Q : Set (Vec d)} {K : ℝ} (hK : 0 ≤ K)
    (T : ScalarL2 Q →L[ℝ] ScalarL2 Q)
    (hT : ∀ f : UnitLoad Q, eLpNorm (T f.1.1) ∞ (volume.restrict Q) ≤ ENNReal.ofReal K)
    (f : ScalarL2 Q) (hf : ∀ᵐ x ∂volume.restrict Q, ‖f x‖ ≤ 1) :
    ∀ᵐ x ∂volume.restrict Q, ‖T f x‖ ≤ K := by
  have hm := memLp_top_of_bound (Lp.aestronglyMeasurable f) 1 hf
  have hu : eLpNorm f ∞ (volume.restrict Q) ≤ 1 := by
    rw [eLpNorm_exponent_top hm.aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_enorm_bound
    filter_upwards [hf] with x hx
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal hx).trans_eq ENNReal.ofReal_one
  have hout : eLpNorm (T f) ∞ (volume.restrict Q) ≤ ENNReal.ofReal K := hT ⟨⟨f, hm⟩, hu⟩
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable (T f))] at hout
  filter_upwards [ae_le_eLpNormEssSup (f := T f) (μ := volume.restrict Q)] with x hx
  rw [← ofReal_norm] at hx
  exact (ENNReal.ofReal_le_ofReal_iff hK).mp (hx.trans hout)

end Interpolation

/-- Proposition 7.3, Step 4. A common L∞ bound for the forward and
adjoint differences also bounds both L² operator norms. -/
public theorem interpolation : interpolationStmt := by
  intro d z r _ Q m T K hK hadj hT
  let : IsFiniteMeasure m := (killed_openCube_domain z r).isFiniteMeasure_restrict_volume
  have h (b : Bool) := Interpolation.ae_bound hK (T b) (hT b)
  intro b
  cases b
  · exact Interpolation.opNorm_le_of_adjoint_bounds (T false) (T true) hK hadj (h false) (h true)
  · refine Interpolation.opNorm_le_of_adjoint_bounds (T true) (T false) hK ?_ (h true) (h false)
    intro f g
    rw [real_inner_comm, ← hadj, real_inner_comm]

end SpontaneousStochasticity.UniformRates
