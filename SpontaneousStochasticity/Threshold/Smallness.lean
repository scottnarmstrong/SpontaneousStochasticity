module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Algsuperdiff.Section5.Support.SmallGammaRpow

/-! # Smallness of the logarithmic correction to the depth rate -/

public section

namespace SpontaneousStochasticity.Threshold

/-- The factor in the exit-threshold tail, before its model-dependent constant. -/
@[expose] noncomputable def exitThresholdRate (gamma : ℝ) : ℝ :=
  gamma⁻¹ * (1 + |Real.log gamma|) ^ (-6 : ℤ)

/-- The cutoff can make the depth rate as large as needed, uniformly over
all positive exponents below it. -/
theorem exists_exitThresholdRate_ge (A : ℝ) (hA : 0 < A) :
    ∃ g : ℝ, 0 < g ∧ ∀ gamma : ℝ, 0 < gamma → gamma ≤ g → A ≤ exitThresholdRate gamma := by
  obtain ⟨g, hg, hsmall⟩ :=
    Algsuperdiff.Section5.Support.exists_sqrt_mul_abs_log_rpow_le
      (K := 64) (q := 6) (eps := A⁻¹) (by norm_num) (by norm_num) (inv_pos.mpr hA)
  refine ⟨min g (Real.exp (-1)), lt_min hg (Real.exp_pos _), ?_⟩
  intro gamma hp hgamma
  have hexp := hgamma.trans (min_le_right _ _)
  have hg1 : gamma ≤ 1 := hexp.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hlog : Real.log gamma ≤ -1 := by
    simpa only [Real.log_exp] using Real.log_le_log hp hexp
  have hlog1 : 1 ≤ |Real.log gamma| := by
    rw [abs_of_nonpos (by linarith only [hlog])]
    linarith only [hlog]
  have hpow : (1 + |Real.log gamma|) ^ (6 : ℕ) ≤ 64 * |Real.log gamma| ^ (6 : ℕ) := by
    calc
      _ ≤ (2 * |Real.log gamma|) ^ (6 : ℕ) :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hlog1]) _
      _ = _ := by ring
  have hsqrt : gamma ≤ Real.sqrt gamma := by
    have hs := Real.sqrt_le_sqrt hg1
    rw [Real.sqrt_one] at hs
    calc gamma = Real.sqrt gamma * Real.sqrt gamma := (Real.mul_self_sqrt hp.le).symm
         _ ≤ Real.sqrt gamma := mul_le_of_le_one_right (Real.sqrt_nonneg _) hs
  have hbound := hsmall gamma hp (hgamma.trans (min_le_left _ _))
  rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, show Real.rpow |Real.log gamma| ((6 : ℕ) : ℝ) = |Real.log gamma| ^ (6 : ℕ)
    from Real.rpow_natCast _ _] at hbound
  have hprod : gamma * (1 + |Real.log gamma|) ^ (6 : ℕ) ≤ A⁻¹ := by
    calc
      _ ≤ Real.sqrt gamma * (64 * |Real.log gamma| ^ (6 : ℕ)) :=
        mul_le_mul hsqrt hpow (by positivity) (Real.sqrt_nonneg _)
      _ ≤ A⁻¹ := by rw [mul_left_comm]; exact hbound
  unfold exitThresholdRate
  rw [show (-6 : ℤ) = -((6 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, ← mul_inv]
  simpa only [inv_inv] using (inv_le_inv₀ (inv_pos.mpr hA) (by positivity :
    0 < gamma * (1 + |Real.log gamma|) ^ (6 : ℕ))).2 hprod

end SpontaneousStochasticity.Threshold
