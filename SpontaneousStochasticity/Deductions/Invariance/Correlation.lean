module

public import SpontaneousStochasticity.Interfaces.Autocorr
public import SpontaneousStochasticity.Interfaces.Coverage.Dilation
public import SpontaneousStochasticity.Scale.Path
import SpontaneousStochasticity.Autocorr.Correlation
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Spatial scaling of autocorrelation and pushforward of two path factors -/

public section

namespace SpontaneousStochasticity.Deductions.Invariance

open Homogenization MarkovProcess MeasureTheory Set
open Interfaces.Autocorr Interfaces.Coverage
open scoped NNReal

noncomputable section

abbrev WholeL2 (d : ℕ) := Lp ℝ 2 (volume.restrict (univ : Set (Vec d)))

variable {d : ℕ}

private theorem amplitude_sq (d m : ℕ) :
    ((3 : ℝ) ^ (-(d : ℝ) * (m : ℝ) / 2)) ^ (2 : ℕ) *
      (((3 : ℝ) ^ (m : ℤ)) ^ d) = 1 := by
  have hp : (0 : ℝ) < 3 := by norm_num
  simp only [← Real.rpow_intCast (3 : ℝ) (m : ℤ),
    ← Real.rpow_mul_natCast hp.le, Int.cast_natCast, ← Real.rpow_add hp]
  rw [show -(d : ℝ) * (m : ℝ) / 2 * ((2 : ℕ) : ℝ) + (m : ℝ) * (d : ℝ) = 0 by
    push_cast
    ring, Real.rpow_zero]

/-- Proposition 11.2. The spatial volume factor cancels the square of the amplitude. -/
theorem autocorrelation_dilated {f F : WholeL2 d} {m : ℕ}
    (hF : (⇑F) =ᵐ[volume] dilatedScalarDatum (⇑f) m) (y : Vec d) :
    scalarAutocorrelation F y = scalarAutocorrelation f ((3 : ℝ) ^ (-(m : ℤ)) • y) := by
  let r : ℝ := (3 : ℝ) ^ (m : ℤ)
  let a : ℝ := (3 : ℝ) ^ (-(d : ℝ) * (m : ℝ) / 2)
  have hr : 0 ≤ r := zpow_nonneg (by norm_num) _
  have hs : (3 : ℝ) ^ (-(m : ℤ)) = r⁻¹ := zpow_neg _ _
  have ht := (measurePreserving_add_right (volume : Measure (Vec d)) y).quasiMeasurePreserving
  rw [scalarAutocorrelation, hs, scalarAutocorrelation]
  calc
    (∫ x, F x * F (x + y)) =
        ∫ x, a ^ 2 * (f (r⁻¹ • x) * f (r⁻¹ • x + r⁻¹ • y)) := by
      apply integral_congr_ae
      filter_upwards [hF, ht.ae_eq_comp hF] with x hx hx'
      rw [hx, show F (x + y) = dilatedScalarDatum (⇑f) m (x + y) from hx']
      simp only [dilatedScalarDatum, hs, smul_add]
      change (a * _) * (a * _) = _
      ring
    _ = ∫ x, f x * f (x + r⁻¹ • y) := by
      rw [integral_const_mul,
        Measure.integral_comp_inv_smul_of_nonneg volume (fun x => f x * f (x + r⁻¹ • y)) hr,
        show Module.finrank ℝ (Vec d) = d from by
          simp only [Vec, Module.finrank_pi, Fintype.card_fin],
        smul_eq_mul, ← mul_assoc, amplitude_sq, one_mul]

/-- The conditional expectation of the datum's autocorrelation for two independent paths. -/
@[expose] def pairCorrelation (f : WholeL2 d) (t : ℝ≥0) (p : PathLaw d) : ℝ :=
  ∫ w : ContinuousPath (Vec d) × ContinuousPath (Vec d),
    scalarAutocorrelation f (w.1 t - w.2 t) ∂(p.toMeasure.prod p.toMeasure)

/-- Pushing the two paths by the same map preserves conditional independence
and dilates their separation in the autocorrelation. -/
theorem pairCorrelation_dilated {f F : WholeL2 d} {m : ℕ}
    (hF : (⇑F) =ᵐ[volume] dilatedScalarDatum (⇑f) m) (clock t : ℝ≥0) (p : PathLaw d) :
    pairCorrelation F (clock * t) p =
      pairCorrelation f t (Scale.affinePullbackLaw 0 ((3 : ℝ) ^ (m : ℤ)) clock p) := by
  let r : ℝ := (3 : ℝ) ^ (m : ℤ)
  let θ := Scale.affinePullbackPath (0 : Vec d) r clock
  have hθ : Measurable θ := (Scale.continuous_affinePullbackPath 0 r clock).measurable
  have ht := (ContinuousPath.continuous_eval (alpha := Vec d) t).measurable
  have hC : Measurable (fun w : ContinuousPath (Vec d) × ContinuousPath (Vec d) =>
      scalarAutocorrelation f (w.1 t - w.2 t)) :=
    (Autocorr.measurable_scalarAutocorrelation f).comp
      ((ht.comp measurable_fst).sub (ht.comp measurable_snd))
  unfold pairCorrelation Scale.affinePullbackLaw
  change _ = ∫ w, scalarAutocorrelation f (w.1 t - w.2 t) ∂((p.map θ).toMeasure.prod (p.map θ).toMeasure)
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_prod_map _ _ hθ hθ,
    integral_map (hθ.prodMap hθ).aemeasurable hC.aestronglyMeasurable]
  apply integral_congr_ae
  refine ae_of_all _ fun w => ?_
  change scalarAutocorrelation F (w.1 (clock * t) - w.2 (clock * t)) =
    scalarAutocorrelation f ((θ w.1) t - (θ w.2) t)
  rw [autocorrelation_dilated hF]
  congr 1
  change (3 : ℝ) ^ (-(m : ℤ)) • (w.1 (clock * t) - w.2 (clock * t)) =
    r⁻¹ • (w.1 (clock * t) - 0) - r⁻¹ • (w.2 (clock * t) - 0)
  rw [zpow_neg, sub_zero, sub_zero, smul_sub]

end

end SpontaneousStochasticity.Deductions.Invariance
