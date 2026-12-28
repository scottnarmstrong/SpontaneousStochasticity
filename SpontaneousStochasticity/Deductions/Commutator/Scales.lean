module

public import SpontaneousStochasticity.Deductions.Commutator.Regimes
public import SpontaneousStochasticity.Deductions.Commutator.Young

/-! # Frequency and smoothing scales in Lemma 10.8 -/

public section

namespace SpontaneousStochasticity.Deductions.Commutator

open MeasureTheory FourierTransform Endpoint
open scoped ENNReal

noncomputable section

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp (α := E) ℂ 2 volume

open scoped SchwartzMap Convolution ContDiff
open MeasureTheory.Measure Function LineDeriv TemperedDistribution

local notation "mulℝ" => ContinuousLinearMap.lsmul ℝ ℝ
local notation "ι₂" => Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2

open scoped Real

@[expose] def freq (γ : ℝ) (l : ℕ) := (2 : ℝ) ^ (γ * (l : ℝ) / 2)
@[expose] def cost (γ : ℝ) (n : ℕ) := (2 : ℝ) ^ (-γ * (n : ℝ) / 2) * Real.sqrt (1 + (n : ℝ))
@[expose] def coeff (γ : ℝ) (u : L²) (l : ℕ) :=
  (2 : ℝ) ^ ((1 - γ / 2) * (l : ℝ)) * ‖band u l‖

theorem freq_coeff (γ : ℝ) (u : L²) (l : ℕ) :
    (2 : ℝ) ^ l * ‖band u l‖ = freq γ l * coeff γ u l := by
  unfold freq coeff
  rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    show γ * (l : ℝ) / 2 + (1 - γ / 2) * l = l by ring, Real.rpow_natCast]

theorem scale_decay {γ : ℝ} (hg' : γ ≤ 1) (n l : ℕ) :
    ((2 : ℝ)⁻¹ ^ (l-n)) ^ 2 * freq γ l ≤ freq γ n * endpointKernel γ (endpointLag n l) := by
  let k := endpointLag n l
  have he : (k : ℝ) = |(n : ℝ) - l| := by
    unfold k endpointLag
    rw [Nat.cast_natAbs]
    push_cast
    rfl
  have ht : γ * (l : ℝ) / 2 - (l-n : ℕ) * 2 ≤ γ * n / 2 + -γ * (k : ℝ) / 2 := by
    rw [he]
    rcases le_total l n with h|h
    · rw [Nat.sub_eq_zero_of_le h, abs_of_nonneg (by exact sub_nonneg.mpr (by exact_mod_cast h))]
      push_cast
      linarith
    · rw [Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
      nlinarith [show (n : ℝ) ≤ l by exact_mod_cast h]
  unfold freq endpointKernel
  rw [inv_pow, inv_pow, ← Real.rpow_natCast (2 ^ (l-n) : ℝ) 2, ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  push_cast
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (by linarith : -((l-n : ℕ) * (2 : ℝ)) + γ * l / 2 ≤ γ * n / 2 + -γ * (k : ℝ) / 2)).trans ?_
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity)
    (Real.one_le_sqrt.mpr (by simp))) (by positivity)

theorem scale_sum {γ : ℝ} (hg' : γ ≤ 1) {u : L²}
    (hu : MemLogarithmicEndpoint γ u) :
    Summable (fun l => coeff γ u l ^ 2 / Real.sqrt (1 + (l : ℝ))) ∧
    (∑' l, coeff γ u l ^ 2 / Real.sqrt (1 + (l : ℝ))) ≤ Real.sqrt (Real.log (Real.exp 1 + 2)) *
      ∫ ξ : E, endpointFourierWeight γ ‖ξ‖ * ‖(𝓕 u) ξ‖ ^ 2 := by
  simpa only [coeff, mul_comm (1 - γ / 2) (_ : ℝ), Real.rpow_natCast_mul
    (by norm_num : (0 : ℝ) ≤ 2)] using band_energy hg' hu

end

end SpontaneousStochasticity.Deductions.Commutator
