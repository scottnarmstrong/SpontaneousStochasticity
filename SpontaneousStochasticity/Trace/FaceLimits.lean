module

public import Homogenization.Sobolev.H1.Definitions
import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.WeakInteriorDQ.DiffQuotientLp

/-!
# One-sided limits of Sobolev functions

A jump of nonzero height across a coordinate plane forces the squared
difference-quotient norm to grow inversely with the width of the crossing
strip. This contradicts the uniform Sobolev difference-quotient estimate.
-/

public section

namespace SpontaneousStochasticity.Trace

open Homogenization MeasureTheory
open scoped ENNReal

variable {d : ℕ}

private theorem trace_shift_apply (h : ℝ) (i j : Fin d) (x : Vec d) :
    euclideanCoordShift h i x j = if j = i then x j + h else x j := by
  by_cases hj : j = i <;> simp [euclideanCoordShift, basisVec, hj]

private theorem trace_strip_volume (x : Vec d) (i : Fin d) {δ t : ℝ}
    (hδ : 0 < δ) (ht : 0 < t) :
    volume (Set.univ.pi (fun j => if j = i then Set.Ioo (x j) (x j + t)
      else Set.Ioo (x j - δ) (x j + δ))) =
        ENNReal.ofReal (t * (2 * δ) ^ (d - 1)) := by
  classical
  rw [volume_pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ite_eq_left rfl,
    Real.volume_Ioo, add_sub_cancel_left]
  rw [show (∏ j ∈ Finset.univ.erase i, volume (if j = i
      then Set.Ioo (x j) (x j + t) else Set.Ioo (x j - δ) (x j + δ))) =
      ∏ _j ∈ Finset.univ.erase i, ENNReal.ofReal (2 * δ) from by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hj), Real.volume_Ioo]
    congr 1
    ring]
  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul ht.le]

private theorem trace_strip_norm_bound {d : ℕ} {S : Set (Vec d)} {f : Vec d → ℝ}
    {ε t m R : ℝ} (hε : 0 < ε) (ht : 0 < t) (hm : 0 < m) (hR : 0 ≤ R)
    (hvol : volume S = ENNReal.ofReal (t * m))
    (hae : ∀ᵐ y ∂volume.restrict S, ‖ε / t‖ ≤ ‖f y‖)
    (hbound : eLpNorm f 2 volume ≤ ENNReal.ofReal R) :
    ε ^ 2 * m ≤ t * R ^ 2 := by
  have hc : eLpNorm (fun _ : Vec d => ε / t) 2 (volume.restrict S) ≤
      ENNReal.ofReal R :=
    (eLpNorm_mono_ae aestronglyMeasurable_const hae).trans ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hbound)
  rw [eLpNorm_const' _ (by norm_num) (by norm_num), Measure.restrict_apply_univ, hvol,
    Real.enorm_eq_ofReal_abs, abs_of_pos (div_pos hε ht),
    show ((2 : ℝ≥0∞).toReal) = 2 by norm_num,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff hR] at hc
  have hroot : 0 ≤ Real.sqrt (t * m) := Real.sqrt_nonneg _
  rw [← Real.sqrt_eq_rpow] at hc
  have hsq := mul_self_le_mul_self (mul_nonneg (div_nonneg hε.le ht.le) hroot) hc
  have hmul := mul_le_mul_of_nonneg_right hsq ht.le
  convert hmul using 1
  · rw [show ε / t * Real.sqrt (t * m) * (ε / t * Real.sqrt (t * m)) =
        (ε / t) ^ 2 * (Real.sqrt (t * m)) ^ 2 by ring, Real.sq_sqrt (by positivity)]
    field_simp
  · ring

/-- Two essential one-sided limits of a whole-space Sobolev function at a
coordinate plane agree. The hypotheses only concern open half-balls. -/
theorem trace_eq_of_essential_halfBall_limits
    (w : H10Function (Set.univ : Set (Vec d))) (i : Fin d)
    (x : Vec d) (a b : ℝ)
    (ha : ∀ ε > 0, ∃ ρ > 0, ∀ᵐ y ∂(volume : Measure (Vec d)),
      y ∈ Metric.ball x ρ → y i < x i → |w.toH1Function.toFun y - a| < ε)
    (hb : ∀ ε > 0, ∃ ρ > 0, ∀ᵐ y ∂(volume : Measure (Vec d)),
      y ∈ Metric.ball x ρ → x i < y i → |w.toH1Function.toFun y - b| < ε) :
    a = b := by
  classical
  by_contra hab
  let ε := |a - b| / 3
  have hε : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hab)) (by norm_num)
  obtain ⟨ρa, hρa, hleft⟩ := ha ε hε
  obtain ⟨ρb, hρb, hright⟩ := hb ε hε
  let δ := min ρa ρb / 2
  have hδ : 0 < δ := half_pos (lt_min hρa hρb)
  have hδa : δ < ρa := (half_lt_self (lt_min hρa hρb)).trans_le (min_le_left ..)
  have hδb : δ < ρb := (half_lt_self (lt_min hρa hρb)).trans_le (min_le_right ..)
  let m := (2 * δ) ^ (d - 1)
  have hm : 0 < m := by dsimp [m]; positivity
  let R := (eLpNorm (fun y => w.toH1Function.grad y i) 2 (volume.restrict Set.univ)).toReal
  let t := min δ (ε ^ 2 * m / (R ^ 2 + 1) / 2)
  have ht : 0 < t := by dsimp [t]; positivity
  have htδ : t ≤ δ := min_le_left ..
  let J (j : Fin d) := if j = i then Set.Ioo (x j) (x j + t)
    else Set.Ioo (x j - δ) (x j + δ)
  let S := Set.univ.pi J
  have hS : MeasurableSet S := by
    apply MeasurableSet.univ_pi
    intro j
    by_cases hj : j = i <;> simp [J, hj]
  have hvol : volume S = ENNReal.ofReal (t * m) := trace_strip_volume x i hδ ht
  have hleft' :=
    (measurePreserving_add_right volume ((-t) • basisVec i)).quasiMeasurePreserving.ae hleft
  have hlarge : ∀ᵐ y ∂volume.restrict S, ‖ε / t‖ ≤
      ‖euclideanBackwardDifferenceQuotient t i w.toH1Function.toFun y‖ := by
    refine (ae_restrict_iff' hS).2 ?_
    filter_upwards [hleft', hright] with y hya hyb hy
    change (euclideanCoordShift (-t) i y ∈ Metric.ball x ρa →
      euclideanCoordShift (-t) i y i < x i → _) at hya
    have hyj := Set.mem_univ_pi.mp hy
    have hyi : y i ∈ Set.Ioo (x i) (x i + t) := by simpa [J] using hyj i
    have hyball : y ∈ Metric.ball x ρb := by
      rw [Metric.mem_ball, dist_pi_lt_iff hρb]
      intro j
      rw [Real.dist_eq, abs_lt]
      by_cases hj : j = i
      · subst j
        exact ⟨by linarith only [hyi.1, hρb], by linarith only [hyi.2, htδ, hδb]⟩
      · have hh : y j ∈ Set.Ioo (x j - δ) (x j + δ) := by simpa [J, hj] using hyj j
        exact ⟨by linarith only [hh.1, hδb], by linarith only [hh.2, hδb]⟩
    have hyshift : euclideanCoordShift (-t) i y ∈ Metric.ball x ρa := by
      rw [Metric.mem_ball, dist_pi_lt_iff hρa]
      intro j
      rw [Real.dist_eq, abs_lt, trace_shift_apply]
      by_cases hj : j = i
      · subst j
        rw [ite_eq_left rfl]
        exact ⟨by linarith only [hyi.1, htδ, hδa], by linarith only [hyi.2, hρa]⟩
      · rw [ite_eq_right hj]
        have hh : y j ∈ Set.Ioo (x j - δ) (x j + δ) := by simpa [J, hj] using hyj j
        exact ⟨by linarith only [hh.1, hδa], by linarith only [hh.2, hδa]⟩
    have hbelow : euclideanCoordShift (-t) i y i < x i := by
      rw [trace_shift_apply, ite_eq_left rfl]
      linarith only [hyi.2]
    have h1 := hya hyshift hbelow
    have h2 := hyb hyball hyi.1
    have htri := abs_sub_le a (w.toH1Function.toFun y) b
    have htri' := abs_sub_le a (w.toH1Function.toFun (euclideanCoordShift (-t) i y))
      (w.toH1Function.toFun y)
    rw [abs_sub_comm a (w.toH1Function.toFun (euclideanCoordShift (-t) i y)),
      abs_sub_comm (w.toH1Function.toFun (euclideanCoordShift (-t) i y))
        (w.toH1Function.toFun y)] at htri'
    change |ε / t| ≤ |(w.toH1Function.toFun y -
      w.toH1Function.toFun (euclideanCoordShift (-t) i y)) / t|
    rw [abs_of_pos (div_pos hε ht), abs_div, abs_of_pos ht, div_le_div_iff_of_pos_right ht]
    change |w.toH1Function.toFun (euclideanCoordShift (-t) i y) - a| < ε at h1
    dsimp [ε] at h1 h2 ⊢
    simp only [euclideanCoordShift_apply] at htri'
    linarith only [htri, htri', h1, h2]
  have hbound := WeakPoissonEquationOn.eLpNorm_h10_backwardDifferenceQuotient_le_eLpNorm_grad
    MeasurableSet.univ w (Set.subset_univ _) ht.ne' i
  have hfin := (w.toH1Function.gradMemL2 i).eLpNorm_ne_top
  have hsq := trace_strip_norm_bound hε ht hm (R := R) ENNReal.toReal_nonneg hvol hlarge
    (by simpa only [R, ENNReal.ofReal_toReal hfin] using hbound)
  have hsmall : t ≤ ε ^ 2 * m / (R ^ 2 + 1) / 2 := min_le_right ..
  have hsmall' : t * (R ^ 2 + 1) ≤ ε ^ 2 * m / 2 := by
    apply (le_div_iff₀ (by positivity : 0 < R ^ 2 + 1)).1
    rw [div_right_comm]
    exact hsmall
  have hmass : 0 < ε ^ 2 * m := by positivity
  rw [mul_add, mul_one] at hsmall'
  linarith only [hsq, hsmall', ht, hmass]

end SpontaneousStochasticity.Trace
