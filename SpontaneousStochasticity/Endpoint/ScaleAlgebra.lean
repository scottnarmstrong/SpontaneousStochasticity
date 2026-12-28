module

public import SpontaneousStochasticity.Endpoint.WeightedSum

/-! # Cancellation of the critical dyadic powers in both commutator regimes -/

public section

namespace SpontaneousStochasticity.Endpoint

/-- The Hölder-logarithmic scale bound without its coefficient-dependent constant. -/
@[expose] noncomputable def endpointModulus (gamma : ℝ) (l : ℕ) : ℝ :=
  (2 : ℝ) ^ (-gamma * (l : ℝ)) * Real.sqrt (1 + (l : ℝ))

private theorem lag_of_le {n l : ℕ} (h : l ≤ n) :
    (endpointLag n l : ℝ) = (n : ℝ) - (l : ℝ) := by
  unfold endpointLag
  have hh : (0 : ℤ) ≤ n - (l : ℤ) := by omega
  exact_mod_cast Int.natAbs_of_nonneg hh

private theorem lag_rev (n l : ℕ) : endpointLag n l = endpointLag l n := by
  unfold endpointLag
  rw [← Int.natAbs_neg ((n : ℤ) - (l : ℤ)), neg_sub]

/-- At low pieces the derivative on the piece costs `2^(γl/2)`, leaving
the off-diagonal decay with exponent `γ/2`. -/
theorem endpoint_low_scale (gamma : ℝ) {n l : ℕ} (h : l ≤ n) :
    endpointModulus gamma n * (2 : ℝ) ^ (gamma * (l : ℝ) / 2) ≤
      (2 : ℝ) ^ (-gamma * (n : ℝ) / 2) * Real.sqrt (1 + (n : ℝ)) *
        endpointKernel gamma (endpointLag n l) := by
  unfold endpointModulus endpointKernel
  have he : (2 : ℝ) ^ (-gamma * (n : ℝ)) * (2 : ℝ) ^ (gamma * (l : ℝ) / 2) =
      (2 : ℝ) ^ (-gamma * (n : ℝ) / 2) * (2 : ℝ) ^ (-gamma * (endpointLag n l : ℝ) / 2) := by
    simp only [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), lag_of_le h]
    congr 1
    ring
  have hr : 1 ≤ Real.sqrt (1 + (endpointLag n l : ℝ)) := by
    have hbase : (1 : ℝ) ≤ 1 + (endpointLag n l : ℝ) :=
      le_add_of_nonneg_right (Nat.cast_nonneg _)
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hbase
  calc
    _ = ((2 : ℝ) ^ (-gamma * (n : ℝ)) * (2 : ℝ) ^ (gamma * (l : ℝ) / 2)) *
        Real.sqrt (1 + (n : ℝ)) := by ring
    _ ≤ _ := by
      rw [he]
      calc
        _ ≤ ((2 : ℝ) ^ (-gamma * (n : ℝ) / 2) * (2 : ℝ) ^ (-gamma * (endpointLag n l : ℝ) / 2) *
            Real.sqrt (1 + (n : ℝ))) * Real.sqrt (1 + (endpointLag n l : ℝ)) :=
          le_mul_of_one_le_right (by positivity) hr
        _ = _ := by ring

/-- At high pieces the unsmoothed residual leaves this factor after the
derivative on the piece has been taken into account. -/
theorem endpoint_high_residual_scale (gamma : ℝ) {n l : ℕ} (h : n ≤ l) :
    endpointModulus gamma l * (2 : ℝ) ^ (gamma * (l : ℝ) / 2) ≤
      (2 : ℝ) ^ (-gamma * (n : ℝ) / 2) * Real.sqrt (1 + (n : ℝ)) *
        endpointKernel gamma (endpointLag n l) := by
  unfold endpointModulus endpointKernel
  have he : (2 : ℝ) ^ (-gamma * (l : ℝ)) * (2 : ℝ) ^ (gamma * (l : ℝ) / 2) =
      (2 : ℝ) ^ (-gamma * (n : ℝ) / 2) * (2 : ℝ) ^ (-gamma * (endpointLag n l : ℝ) / 2) := by
    simp only [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), lag_rev n l, lag_of_le h]
    congr 1
    ring
  have hr : Real.sqrt (1 + (l : ℝ)) ≤
      Real.sqrt (1 + (n : ℝ)) * Real.sqrt (1 + (endpointLag n l : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have hsum : (l : ℝ) = (n : ℝ) + endpointLag n l := by
      rw [lag_rev, lag_of_le h]
      ring
    nlinarith only [hsum, mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
      (Nat.cast_nonneg (α := ℝ) (endpointLag n l))]
  calc
    _ = ((2 : ℝ) ^ (-gamma * (l : ℝ)) * (2 : ℝ) ^ (gamma * (l : ℝ) / 2)) *
        Real.sqrt (1 + (l : ℝ)) := by ring
    _ ≤ _ := by
      rw [he]
      convert mul_le_mul_of_nonneg_left hr (by positivity :
        0 ≤ (2 : ℝ) ^ (-gamma * (n : ℝ) / 2) * (2 : ℝ) ^ (-gamma * (endpointLag n l : ℝ) / 2)) using 1
      ring

/-- The derivative falling on the smoothing kernel at scale `n` costs
`2^n`, and the derivative on the coefficient costs `2^l`. Both have
the high-piece decay when paired with its undifferentiated L² norm. -/
theorem endpoint_high_kernel_scale {gamma : ℝ} (hg : gamma ≤ 1) {n l : ℕ} (h : n ≤ l) :
    (((2 : ℝ) ^ n * endpointModulus gamma n + (2 : ℝ) ^ l * endpointModulus gamma l) *
        (2 : ℝ) ^ (-(1 - gamma / 2) * (l : ℝ))) ≤
      2 * ((2 : ℝ) ^ (-gamma * (n : ℝ) / 2) * Real.sqrt (1 + (n : ℝ)) *
        endpointKernel gamma (endpointLag n l)) := by
  have ho : (2 : ℝ) ^ n * endpointModulus gamma n ≤ (2 : ℝ) ^ l * endpointModulus gamma l := by
    unfold endpointModulus
    have he (k : ℕ) : (2 : ℝ) ^ k * ((2 : ℝ) ^ (-gamma * (k : ℝ)) * Real.sqrt (1 + (k : ℝ))) =
        (2 : ℝ) ^ ((1 - gamma) * (k : ℝ)) * Real.sqrt (1 + (k : ℝ)) := by
      rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 2
      ring
    rw [he, he]
    have hn : (n : ℝ) ≤ l := by exact_mod_cast h
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hg)))
      (Real.sqrt_le_sqrt (add_le_add (le_refl 1) hn)) (Real.sqrt_nonneg _) (by positivity)
  have he : (2 : ℝ) ^ l * (2 : ℝ) ^ (-(1 - gamma / 2) * (l : ℝ)) =
      (2 : ℝ) ^ (gamma * (l : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  calc
    _ ≤ (((2 : ℝ) ^ l * endpointModulus gamma l + (2 : ℝ) ^ l * endpointModulus gamma l) *
        (2 : ℝ) ^ (-(1 - gamma / 2) * (l : ℝ))) :=
      mul_le_mul_of_nonneg_right (add_le_add ho le_rfl) (by positivity)
    _ = 2 * (endpointModulus gamma l *
        ((2 : ℝ) ^ l * (2 : ℝ) ^ (-(1 - gamma / 2) * (l : ℝ)))) := by ring
    _ ≤ _ := by
      rw [he]
      exact mul_le_mul_of_nonneg_left (endpoint_high_residual_scale gamma h) (by norm_num)

end SpontaneousStochasticity.Endpoint
