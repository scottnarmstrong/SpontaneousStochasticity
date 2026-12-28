module

public import SpontaneousStochasticity.Deductions.InterfacesRemarks
public import SpontaneousStochasticity.Interfaces.Invariance
public import SpontaneousStochasticity.Killedgraph.Generator
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Essential bounds of the scalar semigroup resolvent -/

public section

namespace SpontaneousStochasticity.Deductions.BoundedResolvent

open Homogenization MeasureTheory Filter Set TopologicalSpace MarkovProcess MarkovProcess.Semigroup
open Interfaces.Invariance
open scoped ENNReal NNReal Topology

/-- The essential supremum bound is preserved by strong convergence. -/
theorem isClosed_ae_bound {X : Type*} [MeasurableSpace X] (μ : Measure X) (D : ℝ) :
    IsClosed {u : Lp ℝ 2 μ | ∀ᵐ x ∂μ, |u x| ≤ D} := by
  apply isSeqClosed_iff_isClosed.mp
  intro u v hu hv
  obtain ⟨I, _, hI⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  have hall := ae_all_iff.mpr (fun n => hu (I n))
  filter_upwards [hI, hall] with x hx hb
  exact le_of_tendsto' hx.abs hb

/-- Integrating a contraction of the essential supremum norm against the
exponential discount gives the maximum-principle bound. -/
theorem semigroup_resolvent_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (S : StronglyContinuousContractionSemigroup (Lp ℝ 2 μ))
    (lam : PositiveShift) (f : Lp ℝ 2 μ) (D : ℝ) (_hD : 0 ≤ D)
    (hb : ∀ t, ∀ᵐ x ∂μ, |S t f x| ≤ D) :
    ∀ᵐ x ∂μ, |S.resolvent lam f x| ≤ (lam : ℝ)⁻¹ * D := by
  let T : Set (Lp ℝ 2 μ) := {u | ∀ᵐ x ∂μ, |u x| ≤ D}
  have hTc : Convex ℝ T := by
    intro u hu v hv a b ha hb' hab
    filter_upwards [hu, hv, Lp.coeFn_add (a • u) (b • v),
      Lp.coeFn_smul a u, Lp.coeFn_smul b v] with x hx hy hadd hsa hsb
    rw [hadd, Pi.add_apply, hsa, hsb, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    calc
      |a * u x + b * v x| ≤ |a * u x| + |b * v x| := abs_add_le _ _
      _ ≤ a * D + b * D := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb']; gcongr
      _ = D := by rw [← add_mul, hab, one_mul]
  let r : ℝ := lam
  let m : Measure ℝ := volume.restrict (Ioi 0)
  let w (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (r * Real.exp (-r * t))
  have hr : 0 < r := lam.property
  have hw : Measurable w := (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))).ennreal_ofReal
  let m' := m.withDensity w
  have hmass : m' Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have he : Integrable (fun t : ℝ => r * Real.exp (-r * t)) m :=
      (exp_neg_integrableOn_Ioi 0 hr).const_mul r
    rw [← ofReal_integral_eq_lintegral_ofReal he (Eventually.of_forall fun t => by positivity)]
    rw [integral_const_mul, StronglyContinuousContractionSemigroup.integral_exp_neg_mul_Ioi_zero hr]
    rw [mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one]
  let : IsProbabilityMeasure m' := ⟨hmass⟩
  have hfi : Integrable (fun t : ℝ => S t.toNNReal f) m' := by
    apply (integrable_const ‖f‖).mono' (S.continuous_operator_toNNReal f).aestronglyMeasurable
    exact Eventually.of_forall fun t => S.norm_apply_le _ _
  have hmem : (∫ t, S t.toNNReal f ∂m') ∈ T :=
    hTc.integral_mem (isClosed_ae_bound μ D) (Eventually.of_forall fun t => hb t.toNNReal) hfi
  have heq : (∫ t, S t.toNNReal f ∂m') = r • S.resolvent lam f := by
    rw [integral_withDensity_eq_integral_toReal_smul hw (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    rw [S.resolvent_apply, ← integral_smul]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      change (ENNReal.ofReal (r * Real.exp (-r * t))).toReal • S t.toNNReal f =
        r • (Real.exp (-(lam : ℝ) * t) • S t.toNNReal f)
      rw [ENNReal.toReal_ofReal (by positivity), mul_smul]
  rw [heq] at hmem
  filter_upwards [hmem, Lp.coeFn_smul r (S.resolvent lam f)] with x hx he
  rw [he, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr] at hx
  change |S.resolvent lam f x| ≤ r⁻¹ * D
  rw [inv_mul_eq_div]
  exact (le_div_iff₀ hr).2 (by simpa only [mul_comm] using hx)

end SpontaneousStochasticity.Deductions.BoundedResolvent
