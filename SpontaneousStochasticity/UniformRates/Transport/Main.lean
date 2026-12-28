module

public import SpontaneousStochasticity.UniformRates.Interfaces.Closed
import SpontaneousStochasticity.UniformRates.Transport.Discount
import SpontaneousStochasticity.UniformRates.Transport.Distance
import SpontaneousStochasticity.UniformRates.Transport.Scaling

/-! # Deterministic transfer of the closed-cube estimates -/

public section

namespace SpontaneousStochasticity.UniformRates

open Homogenization Resolvent Set Transport

/-- Proposition 7.3, Step 5. The two-viscosity estimate at discount one
on the transformed sample gives the same power on the original cube at
every positive discount, for both signs and both operator norms. -/
theorem transport : transportStmt := by
  intro d _ hd γ hg j M z p hp w hw lam
  let n := M - 1
  let b := (3 : ℝ) ^ (-γ * (n : ℝ))
  let t := (3 : ℝ) ^ ((2 - γ) * (n : ℝ))
  have hb : 0 < b := Real.rpow_pos_of_pos zero_lt_three _
  have ht : 0 < t := Real.rpow_pos_of_pos zero_lt_three _
  let v (u : Ioi (0 : ℝ)) : Ioi (0 : ℝ) := ⟨b * u.val, mul_pos hb u.2⟩
  let l : Ioi (0 : ℝ) := ⟨t * lam.val, mul_pos ht lam.2⟩
  obtain ⟨K, hK, hdiff⟩ := change_discount hg w 0 3 ⟨1, one_pos⟩ l hw
  let C := max (t * K) (lam.val⁻¹ + lam.val⁻¹)
  have hC : 0 < C := (mul_pos ht hK).trans_le (le_max_left _ _)
  have hCb := mul_pos hC (Real.rpow_pos_of_pos hb p)
  refine ⟨C * b ^ p + C * b ^ p, add_pos hCb hCb, ?_⟩
  intro a μ ν hμν _ j' V S
  have he : (C * b ^ p + C * b ^ p) * ν.val ^ p =
      C * (b * ν.val) ^ p + C * (b * ν.val) ^ p := by
    rw [add_mul, Real.mul_rpow hb.le ν.2.le, mul_assoc]
  rw [he]
  apply distance_of_bounds hd hg j' z (zpow_pos zero_lt_three M) μ ν lam
  by_cases h : b * ν.val ≤ 1
  · have horder : v μ ≤ v ν := mul_le_mul_of_nonneg_left (show μ.val ≤ ν.val from hμν) hb.le
    have hu := hdiff a (v μ) (v ν) horder h
    have hs := scale_from_three hg j z M a μ ν lam (K * (b * ν.val) ^ p) hu
    apply hs.mono
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos (v ν).2 p).le
  · have hlarge : 1 ≤ (b * ν.val) ^ p := Real.one_le_rpow (le_of_not_ge h) hp.le
    have htriv := (bounds_R hg j' z (3 ^ M) μ lam).sub (bounds_R hg j' z (3 ^ M) ν lam)
    exact htriv.mono ((le_max_right _ _).trans (le_mul_of_one_le_right hC.le hlarge))

end SpontaneousStochasticity.UniformRates
