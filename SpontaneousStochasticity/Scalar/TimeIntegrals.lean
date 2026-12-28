module

public import SpontaneousStochasticity.Scalar.TestPairing
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Time integration in the scalar energy class -/

public section

namespace SpontaneousStochasticity.Scalar

open Homogenization MeasureTheory Set TopologicalSpace
open Interfaces.Scalar
open scoped Distributions ENNReal InnerProductSpace NNReal

/-- The time square integral on a finite horizon is the squared norm in the time `L²` space. -/
theorem scalar_time_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : ℝ≥0) (a : Lp E 2 (volume.restrict (Ioo (0 : ℝ) (T : ℝ)))) :
    ‖a‖ ^ 2 = ∫ s in (0 : ℝ)..(T : ℝ), ‖a s‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le T.coe_nonneg,
    integral_Ioc_eq_integral_Ioo]
  simp only [real_inner_self_eq_norm_sq]

/-- A time `L²` gradient is integrable up to every time on the same horizon. -/
theorem scalar_gradient_intervalIntegrable {E : Type*} [NormedAddCommGroup E] {D : ℝ → E}
    {T t : ℝ≥0} (ht : t ≤ T) (hD : MemLp D 2 (volume.restrict (Ioo (0 : ℝ) (T : ℝ)))) :
    IntervalIntegrable D volume 0 (t : ℝ) := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le t.coe_nonneg]
  have hi : IntegrableOn D (Ioo (0 : ℝ) (T : ℝ)) volume := hD.integrable (by norm_num)
  exact hi.mono_set (Ioo_subset_Ioo_right (NNReal.coe_le_coe.mpr ht))

/-- Pair a time `L²` gradient with a continuous linear functional and integrate over a
subinterval of the horizon. -/
theorem scalar_time_pairing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T t : ℝ≥0) (ht : t ≤ T) (F : E →L[ℝ] ℝ)
    (a : Lp E 2 (volume.restrict (Ioo (0 : ℝ) (T : ℝ)))) (D : ℝ → E)
    (ha : (⇑a) =ᵐ[volume.restrict (Ioo (0 : ℝ) (T : ℝ))] D) :
    let μ := volume.restrict (Ioo (0 : ℝ) (T : ℝ))
    let Z := indicatorConstLp 2 measurableSet_Ioo (measure_ne_top μ (Ioo (0 : ℝ) t)) (1 : ℝ)
    ⟪Z, F.compLpL 2 μ a⟫_ℝ = ∫ s in (0 : ℝ)..(t : ℝ), F (D s) := by
  dsimp only
  rw [L2.inner_indicatorConstLp_one, intervalIntegral.integral_of_le t.coe_nonneg,
    integral_Ioc_eq_integral_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (Ioo_subset_Ioo_right (NNReal.coe_le_coe.mpr ht))]
  apply integral_congr_ae
  apply ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right (NNReal.coe_le_coe.mpr ht)) le_rfl)
  exact (F.coeFn_compLpL a).trans (ha.fun_comp F)

/-- The compact smooth test equation, expressed by the continuous spatial pairings. -/
theorem scalar_weak_parabolic_iff {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {v : ℝ // 0 < v}) (T : ℝ≥0)
    (f : ScalarL2 (Set.univ : Set (Vec d))) (theta : ℝ≥0 → ScalarL2 (Set.univ : Set (Vec d)))
    (D : ℝ → Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)))
    (hC : ContinuousOn theta (Icc 0 T)) (h0 : theta 0 = f)
    (hD : isScalarSpatialGradientOn T theta D)
    (hA : Continuous (fun x => nu.1 • (1 : Mat d) + anchoredStream hg j x)) :
    isViscousScalarOn hg j nu T f theta D ↔
      ∀ t : ℝ≥0, t ≤ T → ∀ phi : 𝓓((⊤ : Opens (Vec d)), ℝ),
        scalarTestPairing phi (theta t) = scalarTestPairing phi (theta 0) -
          ∫ s in (0 : ℝ)..(t : ℝ), scalarFluxPairing _ hA phi (D s) := by
  simp only [isViscousScalarOn, hC, h0, hD, true_and, scalarTestPairing_apply, scalarFluxPairing_apply]

end SpontaneousStochasticity.Scalar
