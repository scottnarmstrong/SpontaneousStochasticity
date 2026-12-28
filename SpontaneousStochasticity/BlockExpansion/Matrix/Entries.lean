module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Groups
import SpontaneousStochasticity.BlockExpansion.Matrix.Annealed
import SpontaneousStochasticity.BlockExpansion.Matrix.Products
import SpontaneousStochasticity.BlockExpansion.Matrix.Basis
import SpontaneousStochasticity.Energy.Kernels

/-! # The second moment and the signed mean of a cell entry -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Matrix

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support Algsuperdiff.Frozen.Assumptions
open Interfaces.Dirmean Pairing
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open Interfaces.Common

private theorem mean_estimate {L D B t ρ : ℝ} (hb : 0 ≤ B)
    {K X Y E F : ShellSequence d → ℝ}
    (hk : Bound P 16 L K) (hx : Bound P 4 ρ X) (hy : Bound P 8 D Y)
    (he : Bound P 8 (D*t) E) (hf : Bound P 8 (D*t) F)
    {f g : ShellSequence d → ℝ} (hi : Integrable f P.toMeasure) (hj : Integrable g P.toMeasure)
    (h : ∀ᵐ ω ∂P.toMeasure, |g ω - f ω| ≤
      B * (E ω * Y ω) * X ω + B * (K ω * F ω) * X ω) :
    |(∫ ω, f ω ∂P.toMeasure) - ∫ ω, g ω ∂P.toMeasure| ≤
      (B * (D*D) + B * (L*D)) * t * ρ := by
  have ha := ((he.mul hy 4 (by norm_num) (by norm_num)).scale hb).mul hx 2
    (by norm_num) (by norm_num)
  have hc := (((hk.lower (by norm_num)).mul hf 4 (by norm_num) (by norm_num)).scale hb).mul hx 2
    (by norm_num) (by norm_num)
  have H := ha.add hc (by norm_num)
  have hh := H.dominate (hj.sub hi).aestronglyMeasurable h
  rw [abs_sub_comm, ← integral_sub hj hi, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa only [Real.norm_eq_abs, Pi.sub_apply] using
    (integral_abs_le H.pos (by norm_num) hh).trans_eq
      (show _ = (B * (D*D) + B * (L*D)) * t * ρ by ring)

private theorem local_second {B L ρ : ℝ} (hb : 0 ≤ B) {K X : ShellSequence d → ℝ}
    (hk : Bound P 16 L K) (hx : Bound P 4 ρ X) {f : ShellSequence d → ℝ}
    (hm : Measurable f) (h : ∀ᵐ ω ∂P.toMeasure, |f ω| ≤ B * (K ω * K ω) * X ω) :
    eLpNorm f 2 P.toMeasure ≤ ENNReal.ofReal (B * (L*L) * ρ) := by
  have hk' := hk.lower (by norm_num : (8 : ℝ≥0∞) ≤ 16)
  exact (((hk'.mul hk' 4 (by norm_num) (by norm_num)).scale hb).mul hx 2
    (by norm_num) (by norm_num)).dominate hm.aestronglyMeasurable h

end SpontaneousStochasticity.BlockExpansion.Matrix
