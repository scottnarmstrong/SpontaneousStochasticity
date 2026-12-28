module

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.PSeries

/-! # The harmonic weights force a convergent local defect to vanish -/

public section

namespace SpontaneousStochasticity.Endpoint

open Filter
open scoped Topology

/-- A limit whose absolute values are summable against the endpoint harmonic
weights must be zero, as used in the local dissipation argument. -/
theorem eq_zero_of_tendsto_of_summable_endpoint_defect {I : ℕ → ℝ} {D : ℝ}
    (hI : Tendsto I atTop (𝓝 D)) (hs : Summable (fun n => |I n| / (1 + (n : ℝ)))) :
    D = 0 := by
  by_contra hD
  have hpos : 0 < |D| := abs_pos.mpr hD
  have hh : ∀ᶠ n in atTop, |D| / 2 ≤ |I n| :=
    ((tendsto_order.1 hI.abs).1 (|D| / 2) (by linarith)).mono fun _ hn => hn.le
  obtain ⟨N, hN⟩ := eventually_atTop.1 hh
  have hs' : Summable (fun n : ℕ => |I (n + N)| / (1 + ((n + N : ℕ) : ℝ))) :=
    (summable_nat_add_iff N).mpr hs
  have hsmall : Summable (fun n : ℕ => (|D| / 2) * (1 / (1 + ((n + N : ℕ) : ℝ)))) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hs'
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (hN _ (by omega)) (by positivity)
  have htail : Summable (fun n : ℕ => 1 / (1 + ((n + N : ℕ) : ℝ))) :=
    (summable_mul_left_iff (by positivity : |D| / 2 ≠ 0)).mp hsmall
  have hfull : Summable (fun n : ℕ => 1 / (1 + (n : ℝ))) :=
    (summable_nat_add_iff N).mp htail
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  simpa only [Nat.cast_add, Nat.cast_one, add_comm] using hfull

end SpontaneousStochasticity.Endpoint
