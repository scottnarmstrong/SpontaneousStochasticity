module

public import SpontaneousStochasticity.Statements.Defs.MemLocalSobolev
import SpontaneousStochasticity.Fractional.BesselNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The logarithmically weakened endpoint Fourier condition -/

public section

namespace SpontaneousStochasticity.Endpoint

open Homogenization MeasureTheory TemperedDistribution FourierTransform
open scoped ENNReal Distributions

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp (α := E) ℂ 2 volume

/-- The endpoint Fourier weight, including the inhomogeneous low
frequencies. -/
@[expose] noncomputable def endpointFourierWeight (gamma r : ℝ) : ℝ :=
  (1 + r ^ (2 : ℕ)) ^ (1 - gamma / 2) / Real.sqrt (Real.log (Real.exp 1 + r))

/-- The weakened endpoint condition, stated using the Plancherel transform. -/
@[expose] def MemLogarithmicEndpoint (gamma : ℝ) (u : L²) : Prop :=
  (∫⁻ ξ : E, ENNReal.ofReal (endpointFourierWeight gamma ‖ξ‖) *
    ‖(𝓕 u) ξ‖ₑ ^ (2 : ℕ) ∂volume) < ⊤

private theorem log_one_le {r : ℝ} (hr : 0 ≤ r) :
    1 ≤ Real.log (Real.exp 1 + r) := by
  calc
    1 = Real.log (Real.exp 1) := (Real.log_exp _).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right hr)

private theorem endpointFourierWeight_le (gamma : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    endpointFourierWeight gamma r ≤ (1 + r ^ (2 : ℕ)) ^ (1 - gamma / 2) := by
  apply div_le_self (by positivity)
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (log_one_le hr)

/-- Membership at the unweakened order implies the logarithmic endpoint condition. -/
theorem memLogarithmicEndpoint_of_besselPotential (gamma : ℝ) (u v : L²)
    (h : besselPotential E ℂ (1 - gamma / 2) (Lp.toTemperedDistribution u) =
      Lp.toTemperedDistribution v) : MemLogarithmicEndpoint gamma u := by
  unfold MemLogarithmicEndpoint
  refine lt_of_le_of_lt ?_ (show ENNReal.ofReal ‖v‖ ^ (2 : ℕ) < ⊤ by finiteness)
  apply le_trans _ ((Fractional.exists_besselPotential_eq_lp_norm_le_iff
    (1 - gamma / 2) u (norm_nonneg v)).mp ⟨v, h, le_rfl⟩)
  exact lintegral_mono fun ξ => mul_le_mul_left
    (ENNReal.ofReal_le_ofReal (endpointFourierWeight_le gamma (norm_nonneg ξ))) _

private theorem subcritical_weight_le {gamma s : ℝ} (hs : s < 1 - gamma / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r →
      (1 + r ^ (2 : ℕ)) ^ s ≤ C * endpointFourierWeight gamma r := by
  let δ := 1 - gamma / 2 - s
  have hδ : 0 < δ := sub_pos.mpr hs
  let A := (Real.exp 1 + 1) ^ (2 * δ) / (2 * δ)
  refine ⟨Real.sqrt A, Real.sqrt_nonneg _, fun r hr => ?_⟩
  let t := 1 + r ^ (2 : ℕ)
  have ht : 0 < t := by dsimp [t]; positivity
  have hbase : Real.exp 1 + r ≤ (Real.exp 1 + 1) * t := by
    have hr' : r ≤ t := by dsimp [t]; nlinarith [sq_nonneg (r - 1 / 2)]
    calc
      Real.exp 1 + r ≤ Real.exp 1 * t + t :=
        add_le_add (le_mul_of_one_le_right (Real.exp_pos _).le (by dsimp [t]; exact le_add_of_nonneg_right (sq_nonneg r))) hr'
      _ = _ := by ring
  have hlog : Real.log (Real.exp 1 + r) ≤ A * (t ^ δ) ^ (2 : ℕ) := by
    calc
      _ ≤ (Real.exp 1 + r) ^ (2 * δ) / (2 * δ) :=
        Real.log_le_rpow_div (by positivity) (by positivity)
      _ ≤ ((Real.exp 1 + 1) * t) ^ (2 * δ) / (2 * δ) :=
        div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (by positivity) hbase (by positivity)) (by positivity)
      _ = _ := by
        rw [Real.mul_rpow (by positivity) ht.le, ← Real.rpow_mul_natCast ht.le]
        push_cast
        rw [mul_comm δ 2]
        unfold A
        ring
  have hroot := Real.sqrt_le_sqrt hlog
  rw [Real.sqrt_mul (by dsimp [A]; positivity), Real.sqrt_sq (Real.rpow_nonneg ht.le _)]
    at hroot
  have hpos : 0 < Real.sqrt (Real.log (Real.exp 1 + r)) :=
    Real.sqrt_pos.mpr (zero_lt_one.trans_le (log_one_le hr))
  change t ^ s ≤ Real.sqrt A * (t ^ (1 - gamma / 2) / _)
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hpos).mpr
  calc
    _ ≤ t ^ s * (Real.sqrt A * t ^ δ) :=
      mul_le_mul_of_nonneg_left hroot (Real.rpow_nonneg ht.le _)
    _ = _ := by
      rw [mul_left_comm, ← Real.rpow_add ht]
      congr 2
      dsimp [δ]
      ring

/-- The logarithmic condition gives every strictly subcritical Bessel order. -/
theorem MemLogarithmicEndpoint.exists_besselPotential_of_lt {gamma s : ℝ} {u : L²}
    (hu : MemLogarithmicEndpoint gamma u) (hs : s < 1 - gamma / 2) :
    ∃ v : L², besselPotential E ℂ s (Lp.toTemperedDistribution u) =
      Lp.toTemperedDistribution v := by
  obtain ⟨C, hC, hweight⟩ := subcritical_weight_le hs
  let I := ∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ (2 : ℕ)) ^ s) *
    ‖(𝓕 u) ξ‖ₑ ^ (2 : ℕ) ∂volume
  have hI : I < ⊤ := by
    have hm : Measurable (fun ξ : E => ENNReal.ofReal (endpointFourierWeight gamma ‖ξ‖) *
        ‖(𝓕 u) ξ‖ₑ ^ (2 : ℕ)) := by
      apply Measurable.fun_mul
      · unfold endpointFourierWeight
        fun_prop
      · exact (Lp.stronglyMeasurable _).measurable.enorm.pow_const _
    rw [MemLogarithmicEndpoint] at hu
    refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C)) hu)
    rw [← lintegral_const_mul _ hm]
    apply lintegral_mono
    intro ξ
    dsimp only
    rw [← mul_assoc, ← ENNReal.ofReal_mul hC]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hweight ‖ξ‖ (norm_nonneg ξ))) _
  have hrad : I ≤ ENNReal.ofReal (Real.sqrt I.toReal) ^ (2 : ℕ) := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hI.ne]
  obtain ⟨v, hv, _⟩ :=
    (Fractional.exists_besselPotential_eq_lp_norm_le_iff s u (Real.sqrt_nonneg _)).mpr hrad
  exact ⟨v, hv⟩

/-- The local critical condition gives precisely the logarithmic condition on the Fourier
transforms of all supported cutoffs. -/
theorem MemLocalSobolev.exists_cutoff_memLogarithmicEndpoint {gamma : ℝ}
    {U : TopologicalSpace.Opens (Vec d)} {f : Vec d → ℝ}
    (hf : MemLocalSobolev (1 - gamma / 2) U f) (zeta : 𝓓(U, ℝ)) :
    ∃ u : L², (∀ᵐ x : E ∂volume, u x =
      Complex.ofReal (zeta (WithLp.ofLp x) * f (WithLp.ofLp x))) ∧
      MemLogarithmicEndpoint gamma u := by
  obtain ⟨_, u, v, hu, hv, _⟩ := hf zeta
  exact ⟨u, hu, memLogarithmicEndpoint_of_besselPotential gamma u v hv⟩

end SpontaneousStochasticity.Endpoint
