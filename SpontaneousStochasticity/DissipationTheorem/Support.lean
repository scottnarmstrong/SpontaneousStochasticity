module

public import SpontaneousStochasticity.Interfaces.Autocorr
import SpontaneousStochasticity.Autocorr.Correlation

/-! # Autocorrelation of a ball-supported scalar datum -/

public section

namespace SpontaneousStochasticity.DissipationTheorem

open Homogenization MeasureTheory Set

/-- The autocorrelation is bounded by the initial energy on the overlap
of the two support balls and vanishes beyond their overlap distance. -/
theorem dissipation_autocorrelation_support {d : ℕ} (ell : ℝ)
    (f : Lp ℝ 2 (volume.restrict (univ : Set (Vec d))))
    (hs : ∃ z : Vec d, ∀ᵐ x ∂volume,
      ell < ‖WithLp.toLp 2 (x - z)‖ → f x = 0)
    (y : Vec d) :
    |Interfaces.Autocorr.scalarAutocorrelation f y| ≤
      {y : Vec d | ‖WithLp.toLp 2 y‖ ≤ 2 * ell}.indicator (fun _ => ‖f‖ ^ 2) y := by
  by_cases hy : y ∈ {w : Vec d | ‖WithLp.toLp 2 w‖ ≤ 2 * ell}
  · rw [indicator_of_mem hy]
    exact Autocorr.scalarAutocorrelation_abs_le f y
  · rw [indicator_of_notMem hy]
    obtain ⟨z, hz⟩ := hs
    have hz' : ∀ᵐ x ∂volume, ell < ‖WithLp.toLp 2 ((x + y) - z)‖ → f (x + y) = 0 := by
      exact (measurePreserving_add_right (volume : Measure (Vec d)) y).quasiMeasurePreserving.ae hz
    have hzero : Interfaces.Autocorr.scalarAutocorrelation f y = 0 := by
      rw [Interfaces.Autocorr.scalarAutocorrelation, ← integral_zero (α := Vec d) (G := ℝ)]
      apply integral_congr_ae
      filter_upwards [hz, hz'] with x hx hxy
      by_cases hx' : ell < ‖WithLp.toLp 2 (x - z)‖
      · rw [hx hx', zero_mul]
      · have hd : ell < ‖WithLp.toLp 2 (x + y - z)‖ := by
          by_contra! h
          apply hy
          have he : WithLp.toLp 2 y =
              WithLp.toLp 2 (x + y - z) - WithLp.toLp 2 (x - z) := by
            apply WithLp.ofLp_injective
            change y = (x + y - z) - (x - z)
            abel
          calc
            ‖WithLp.toLp 2 y‖ ≤
                ‖WithLp.toLp 2 (x + y - z)‖ + ‖WithLp.toLp 2 (x - z)‖ :=
              he ▸ norm_sub_le _ _
            _ ≤ 2 * ell := by linarith only [h, le_of_not_gt hx']
        rw [hxy hd, mul_zero]
    rw [hzero, abs_zero]

end SpontaneousStochasticity.DissipationTheorem
