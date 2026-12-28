module

public import SpontaneousStochasticity.Gaussian.Profile.Basic
public import SpontaneousStochasticity.Statements.Defs.Gaussian.ProfileAutocorr
public import SpontaneousStochasticity.Statements.Defs.Gaussian.GaussianCstar
import Homogenization.Ambient.BlockMatrix
import Mathlib.MeasureTheory.Function.L2Space

/-! # Range, symmetry and positivity for the Gaussian profile autocorrelation -/

public section

namespace SpontaneousStochasticity.Gaussian

open Homogenization Homogenization.Book.Ch02 MeasureTheory Set Function Filter

variable {d : ℕ} {psi : Vec d → ℝ} {a : ℝ} {R : Mat d} {z : Vec d}

private theorem vecNorm_sub_le (x y : Vec d) :
    vecNorm (x - y) ≤ vecNorm x + vecNorm y := by
  change ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) - WithLp.toLp 2 y‖ ≤ _
  exact norm_sub_le _ _

/-- Two translates of the profile at distance at least `√d` have disjoint support. -/
theorem profileAutocorr_eq_zero_of_le (hpsi : IsShellProfile d psi) :
    Real.sqrt d ≤ vecNorm z → profileAutocorr psi z = 0 := by
  intro hz
  obtain ⟨ρ, hρ, hs⟩ := exists_tsupport_radius_lt hpsi
  unfold profileAutocorr
  have he (u : Vec d) : psi u * psi (u + z) = 0 := by
    by_contra hn
    obtain ⟨hu, huz⟩ := mul_ne_zero_iff.mp hn
    have hu' : vecNorm u ≤ ρ := hs (subset_tsupport psi hu)
    have huz' : vecNorm (u + z) ≤ ρ := hs (subset_tsupport psi huz)
    have ht := vecNorm_sub_le (u + z) u
    rw [add_sub_cancel_left] at ht
    linarith only [hu', huz', ht, hρ, hz]
  simp only [he, integral_zero]

/-- The profile autocorrelation inherits signed-permutation invariance. -/
theorem profileAutocorr_signedPerm (hpsi : IsShellProfile d psi) :
    IsSignedPermutationMatrix R → profileAutocorr psi (matVecMul R z) = profileAutocorr psi z := by
  intro hR
  unfold profileAutocorr
  rw [← (measurePreserving_matVecMul_signedPermutation hR).integral_comp
    (signedPermutationHomeomorph R hR).measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with u
  rw [← matVecMul_add, hpsi.signedPerm_invariant R hR, hpsi.signedPerm_invariant R hR]

/-- The autocorrelation at zero is the squared `L²` norm of the profile. -/
theorem profileAutocorr_zero : profileAutocorr psi 0 = ∫ x, psi x ^ 2 := by
  simp only [profileAutocorr, add_zero, pow_two]

/-- The squared `L²` norm of an admissible profile is positive. -/
theorem integral_sq_pos (hpsi : IsShellProfile d psi) : 0 < ∫ x, psi x ^ 2 := by
  apply (integral_pos_iff_support_of_nonneg (fun x => sq_nonneg (psi x))
    (memLp_shellProfile hpsi).integrable_sq).mpr
  have ho : IsOpen (support fun x => psi x ^ 2) :=
    isOpen_ne_fun (hpsi.smooth.continuous.pow 2) continuous_const
  obtain ⟨x, hx⟩ : (support psi).Nonempty := support_nonempty_iff.mpr hpsi.ne_zero
  exact ho.measure_pos volume ⟨x, pow_ne_zero 2 hx⟩

/-- The Gaussian example has strictly positive `c*` for nonzero amplitude in dimension at least two. -/
theorem gaussianCstar_pos (hd : 2 ≤ d) (hpsi : IsShellProfile d psi) (ha : a ≠ 0) :
    0 < gaussianCstar d a psi := by
  have hd' : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr hd') (sq_pos_of_ne_zero ha))
    (integral_sq_pos hpsi)) (mul_pos (by linarith) (Real.log_pos (by norm_num)))

/-- The autocorrelation is continuous by dominated convergence. -/
theorem continuous_profileAutocorr (hpsi : IsShellProfile d psi) :
    Continuous (profileAutocorr psi) := by
  have hc := hpsi.smooth.continuous
  have hs := hasCompactSupport_shellProfile hpsi
  obtain ⟨C, hC⟩ := hc.norm.bddAbove_range_of_hasCompactSupport hs.norm
  have hi : Integrable psi volume := hc.integrable_of_hasCompactSupport hs
  unfold profileAutocorr
  refine continuous_iff_continuousAt.mpr fun z =>
    continuousAt_of_dominated (bound := fun u => ‖psi u‖ * C) ?_ ?_ (hi.norm.mul_const C) ?_
  · exact Eventually.of_forall fun v =>
      (hc.mul (hc.comp (continuous_id.add continuous_const))).aestronglyMeasurable
  · exact Eventually.of_forall fun v => Eventually.of_forall fun u => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC (mem_range_self (u + v))) (norm_nonneg _)
  · exact Eventually.of_forall fun u =>
      (continuous_const.mul (hc.comp (continuous_const.add continuous_id))).continuousAt

end SpontaneousStochasticity.Gaussian
