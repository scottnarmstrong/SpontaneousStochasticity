module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The normalized Newtonian kernel

The kernel and its size bound are adapted from
Ported from elliptic_regularity@1e29da02bcc6e3c2359a5b8e0559e76d02ec4002: PDEFoundation/Analysis/Newtonian/Defs.lean
Ported from elliptic_regularity@1e29da02bcc6e3c2359a5b8e0559e76d02ec4002: PDEFoundation/Analysis/Newtonian/Potential/KernelBounds.lean
-/

public section

open MeasureTheory Set Metric

namespace SpontaneousStochasticity.Newton

noncomputable section

/-- The area of the Euclidean unit sphere, in the normalization of Lebesgue measure. -/
@[expose] def newtonSphereArea (d : ℕ) : ℝ :=
  (d : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (ball 0 1)

/-- The gradient of the Laplace fundamental solution, with its value at zero set to zero
by the convention for division. -/
@[expose] def newtonKernel {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (newtonSphereArea d)⁻¹ • (‖x‖ ^ d)⁻¹ • x

theorem newton_sphereArea_pos {d : ℕ} (hd : 0 < d) : 0 < newtonSphereArea d :=
  mul_pos (Nat.cast_pos.mpr hd) <|
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

theorem newton_sphereArea_eq {d : ℕ} :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real univ = newtonSphereArea d := by
  rw [Measure.toSphere_real_apply_univ, newtonSphereArea, finrank_euclideanSpace,
    Fintype.card_fin]

theorem newton_kernel_measurable {d : ℕ} :
    Measurable (@newtonKernel d) := by
  unfold newtonKernel
  have hn : Measurable (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ d) :=
    measurable_norm.pow_const d
  exact (measurable_const (a := (newtonSphereArea d)⁻¹)).smul (hn.inv.smul measurable_id)

theorem newton_kernel_norm_le {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖newtonKernel x‖ ≤ (newtonSphereArea d)⁻¹ * ‖x‖ ^ ((1 : ℝ) - d) := by
  have ha := (newton_sphereArea_pos hd).le
  by_cases hx : x = 0
  · subst x
    simp only [newtonKernel, smul_zero, norm_zero]
    exact mul_nonneg (inv_nonneg.mpr ha) (Real.rpow_nonneg (by positivity) _)
  · have hn := norm_pos_iff.mpr hx
    rw [newtonKernel, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha),
      Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hn.le _)),
      Real.rpow_sub hn, Real.rpow_one, Real.rpow_natCast, div_eq_mul_inv]
    exact le_of_eq (by ac_rfl)

end

end SpontaneousStochasticity.Newton
