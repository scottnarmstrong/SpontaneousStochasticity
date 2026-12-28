module

public import SpontaneousStochasticity.UniformRates.Interfaces.Averages
import SpontaneousStochasticity.Iterlip.Single
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Lipschitz dependence on logarithmic viscosity in Proposition 7.3 -/

public section

namespace SpontaneousStochasticity.UniformRates.LogMeans

open Homogenization MeasureTheory Resolvent Set Pairing
open scoped ENNReal

variable {d : ℕ} [NeZero d] {γ : ℝ}

open DivergenceFormProcess.Form.ZeroTraceSobolev

private theorem floor_le (a : Ioi (0 : ℝ)) {s : ℝ} (hs : s ≤ 1) :
    a.1 / 2 ≤ (logViscosity a s).1 := by
  change _ ≤ a.1 * (2 : ℝ) ^ (-s)
  rw [div_eq_mul_inv, ← Real.rpow_neg_one]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (neg_le_neg hs)) a.2.le

private theorem viscosity_change (a : Ioi (0 : ℝ)) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    |(logViscosity a s).1 - (logViscosity a t).1| ≤ |s - t| * (4 * 1 * (a.1 / 2)) := by
  have ha : 0 < a.1 := a.2
  have hlog : |Real.log 2 * (t - s)| ≤ |s - t| := by
    rw [abs_mul, abs_sub_comm t s, abs_of_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
    exact mul_le_of_le_one_left (abs_nonneg _) (by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
  have he := Real.abs_exp_sub_one_le (hlog.trans (abs_sub_le_iff.mpr
    ⟨by linarith [hs.2, ht.1], by linarith [ht.2, hs.1]⟩))
  have hfac : (logViscosity a s).1 - (logViscosity a t).1 =
      a.1 * (2 : ℝ) ^ (-t) * (Real.exp (Real.log 2 * (t - s)) - 1) := by
    change a.1 * (2 : ℝ) ^ (-s) - a.1 * (2 : ℝ) ^ (-t) = _
    rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_sub, mul_one, mul_assoc,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show -t + (t - s) = -s by ring]
  rw [hfac, abs_mul, abs_of_pos (show 0 < a.1 * (2 : ℝ) ^ (-t) by positivity)]
  have hu : (2 : ℝ) ^ (-t) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr ht.1)
  exact (mul_le_mul (mul_le_of_le_one_right ha.le hu)
    (he.trans (mul_le_mul_of_nonneg_left hlog (by norm_num))) (abs_nonneg _) ha.le).trans_eq
      (by ring)

/-- At unit discount, the L² operator has Lipschitz constant one in log time. -/
theorem log_lipschitz (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (j : OmegaReg d γ)
    (a : Ioi (0 : ℝ)) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (f : ScalarL2 (openCube (0 : Vec d) 3)) :
    ‖toL2 (killedResolvent hg j 0 3 (logViscosity a s).2 zero_le_one f) -
      toL2 (killedResolvent hg j 0 3 (logViscosity a t).2 zero_le_one f)‖ ≤ |s - t| * ‖f‖ := by
  refine (killedResolvent_viscosity_lipschitz hg j 0 3 (half_pos a.2)
    (floor_le a hs.2) (floor_le a ht.2) zero_lt_one f).trans ?_
  have ha : 0 < a.1 := a.2
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr
    (viscosity_change a hs ht)) (norm_nonneg _)

omit [NeZero d] in
/-- The L² norm of a unit load is bounded by the square root of the cube volume. -/
theorem load_norm (f : UnitLoad (openCube (0 : Vec d) 3)) :
    ‖f.1.1‖ ≤ Real.sqrt (3 ^ d) := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 2) (q := ∞) le_top
    f.1.2.aestronglyMeasurable
  rw [Measure.restrict_apply_univ, Classical.volume_openCube_side _ zero_lt_three,
    ENNReal.toReal_ofNat, ENNReal.toReal_top, div_zero, sub_zero] at h
  have h' := h.trans (mul_le_of_le_one_left bot_le f.2)
  rw [Lp.norm_def]
  refine (ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    ENNReal.ofReal_ne_top) h').trans_eq ?_
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow]

/-- On regular samples the closed-cube extension represents the signed L² solution. -/
theorem unit_ae (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (j : OmegaReg d γ) (b : Bool) (ν : Ioi (0 : ℝ)) (f : UnitLoad (openCube (0 : Vec d) 3)) :
    pairingClosedMapExtension (unitRep hd hg j.1 b ν f) =ᵐ[volume.restrict (openCube 0 3)]
      toL2 (killedResolvent hg (if b then killedNegateSample j else j) 0 3 ν.2 zero_le_one f.1.1) := by
  have hv := ((killedResolventRep_spec hd hg (if b then killedNegateSample j else j)
    0 zero_lt_three ν.2 zero_le_one f.1.1 f.1.2 _).2 rfl).2
  filter_upwards [hv, ae_restrict_mem (killed_openCube_domain (0 : Vec d) 3).isOpen.measurableSet]
    with y hy hyQ
  rw [pairingClosedMapExtension, dite_eq_left (subset_closure hyQ)]
  simp only [unitRep, killedExtendRegular, dite_eq_left j.2]
  exact (hy (subset_closure hyQ)).symm

end SpontaneousStochasticity.UniformRates.LogMeans
