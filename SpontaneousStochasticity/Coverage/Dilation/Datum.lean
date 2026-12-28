module

public import SpontaneousStochasticity.Interfaces.Coverage.Dilation
public import SpontaneousStochasticity.Scale.Path
import SpontaneousStochasticity.Scalar.Variance
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-! # The normalized triadic dilation of an L² datum and its path orbit -/

public section

namespace SpontaneousStochasticity.Coverage

open Homogenization MarkovProcess MarkovProcess.Semigroup MeasureTheory
open Interfaces.Coverage Interfaces.Invariance
open scoped NNReal

variable {d : ℕ}

private theorem dilation_amplitude_sq (d m : ℕ) :
    ((3 : ℝ) ^ (-(d : ℝ) * (m : ℝ) / 2)) ^ (2 : ℕ) *
      (((3 : ℝ) ^ (m : ℤ)) ^ d) = 1 := by
  have hp : (0 : ℝ) < 3 := by norm_num
  simp only [← Real.rpow_intCast (3 : ℝ) (m : ℤ),
    ← Real.rpow_mul_natCast hp.le, Int.cast_natCast, ← Real.rpow_add hp]
  rw [show -(d : ℝ) * (m : ℝ) / 2 * ((2 : ℕ) : ℝ) + (m : ℝ) * (d : ℝ) = 0 by
    push_cast
    ring, Real.rpow_zero]

/-- Pulling a Lebesgue almost-everywhere identity back by triadic dilation preserves it. -/
private theorem dilation_ae_comp {f g : Vec d → ℝ} (h : f =ᵐ[volume] g) (m : ℕ) :
    dilatedScalarDatum f m =ᵐ[volume] dilatedScalarDatum g m := by
  have hs : (3 : ℝ) ^ (-(m : ℤ)) ≠ 0 := zpow_ne_zero _ (by norm_num)
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure (Vec d)) hs).ae_eq_comp h]
    with x hx
  exact congrArg ((3 : ℝ) ^ (-(d : ℝ) * (m : ℝ) / 2) * ·) hx

/-- The factor in the dilation of a scalar exactly cancels the Jacobian in its energy. -/
theorem dilation_norm_eq
    {f F : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))} {m : ℕ}
    (hF : (⇑F) =ᵐ[volume] dilatedScalarDatum (⇑f) m) : ‖F‖ = ‖f‖ := by
  have hsq : ‖F‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [← Scalar.scalar_integral_sq_eq F, ← Scalar.scalar_integral_sq_eq f]
    calc
      (∫ x, F x ^ 2) = ∫ x, (dilatedScalarDatum (⇑f) m x) ^ 2 :=
        integral_congr_ae (hF.mono fun _ hx => congrArg (· ^ (2 : ℕ)) hx)
      _ = ∫ x, ((3 : ℝ) ^ (-(d : ℝ) * (m : ℝ) / 2)) ^ (2 : ℕ) *
          (f (((3 : ℝ) ^ (m : ℤ))⁻¹ • x)) ^ (2 : ℕ) := by
        simp only [dilatedScalarDatum, zpow_neg, mul_pow]
      _ = ∫ x, f x ^ 2 := by
        rw [integral_const_mul,
          Measure.integral_comp_inv_smul_of_nonneg volume (fun x => f x ^ (2 : ℕ))
            (zpow_nonneg (by norm_num) (m : ℤ)),
          show Module.finrank ℝ (Vec d) = d from by
            simp only [Vec, Module.finrank_pi, Fintype.card_fin],
          smul_eq_mul, ← mul_assoc, dilation_amplitude_sq, one_mul]
  nlinarith only [norm_nonneg F, norm_nonneg f, hsq]

/-- Every dilated datum represents a unique L² class. -/
theorem dilation_datum_existsUnique
    (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))) (m : ℕ) :
    ∃! F : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))),
      (⇑F) =ᵐ[volume] dilatedScalarDatum (⇑f) m := by
  let r : ℝ := (3 : ℝ) ^ (-(m : ℤ))
  have hr : r ≠ 0 := zpow_ne_zero _ (by norm_num)
  let e : Vec d ≃ᵐ Vec d := MeasurableEquiv.smul₀ r hr
  have hf : MemLp (⇑f) 2 (volume : Measure (Vec d)) := by
    simpa only [Measure.restrict_univ] using Lp.memLp f
  have hmap : MemLp (⇑f) 2 ((volume : Measure (Vec d)).map e) := by
    change MemLp (⇑f) 2 (Measure.map (r • ·) volume)
    rw [Measure.map_addHaar_smul volume hr]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  have hc : MemLp ((⇑f) ∘ e) 2 volume := e.memLp_map_measure_iff.mp hmap
  have hD : MemLp (dilatedScalarDatum (⇑f) m) 2
      (volume.restrict (Set.univ : Set (Vec d))) := by
    exact (hc.const_smul ((3 : ℝ) ^ (-(d : ℝ) * (m : ℝ) / 2))).mono_measure
      Measure.restrict_le_self
  refine ⟨hD.toLp _, ?_, ?_⟩
  · simpa only [Measure.restrict_univ] using hD.coeFn_toLp
  · intro F hF
    apply Lp.ext
    exact (hF.filter_mono (ae_mono Measure.restrict_le_self)).trans hD.coeFn_toLp.symm

/-- The covariance of two path families conjugates their L² orbits by
the normalized dilation. -/
theorem dilation_orbit_ae
    {L K : Vec d → PathLaw d}
    {S R : StronglyContinuousContractionSemigroup
      (Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))))}
    (hS : isWholeSpacePathSemigroup L S) (hR : isWholeSpacePathSemigroup K R)
    {f F : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))}
    {m : ℕ} (hF : (⇑F) =ᵐ[volume] dilatedScalarDatum (⇑f) m) (clock t : ℝ≥0)
    (hcov : ∀ x, Scale.affinePullbackLaw 0 ((3 : ℝ) ^ (m : ℤ)) clock (L x) =
      K ((3 : ℝ) ^ (-(m : ℤ)) • x)) :
    (⇑(S (clock * t) F)) =ᵐ[volume] dilatedScalarDatum (⇑(R t f)) m := by
  let a := (3 : ℝ) ^ (-(d : ℝ) * (m : ℝ) / 2)
  let r : ℝ := (3 : ℝ) ^ (-(m : ℤ))
  let s : ℝ := (3 : ℝ) ^ (m : ℤ)
  have hrs : r = s⁻¹ := zpow_neg _ _
  have hr : r ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure (Vec d)) hr
  have hf : AEStronglyMeasurable (⇑f) (volume : Measure (Vec d)) := by
    simpa only [Measure.restrict_univ] using Lp.aestronglyMeasurable f
  let g := hf.mk (⇑f)
  have hg : Measurable g := hf.stronglyMeasurable_mk.measurable
  have hgF : dilatedScalarDatum g m =ᵐ[volume] F :=
    (dilation_ae_comp hf.ae_eq_mk.symm m).trans hF.symm
  have hgD : Measurable (dilatedScalarDatum g m) :=
    measurable_const.mul (hg.comp (measurable_const_smul r))
  filter_upwards [(hS F).2 _ hgD hgF (clock * t),
    hq.ae ((hR f).2 g hg hf.ae_eq_mk.symm t)] with x hx hy
  rw [hx.2]
  change (∫ w : ContinuousPath (Vec d), a * g (r • w (clock * t)) ∂(L x).toMeasure) =
    a * R t f (r • x)
  rw [hy.2, ← hcov x, integral_const_mul]
  congr 1
  let θ := Scale.affinePullbackPath (0 : Vec d) s clock
  have hθ : Measurable θ := (Scale.continuous_affinePullbackPath 0 s clock).measurable
  change _ = ∫ w, g (w t) ∂((L x).map θ).toMeasure
  have hgt : Measurable (fun w : ContinuousPath (Vec d) => g (w t)) :=
    hg.comp (ContinuousPath.continuous_eval t).measurable
  rw [ProbabilityMeasure.toMeasure_map, integral_map hθ.aemeasurable hgt.aestronglyMeasurable]
  congr 1
  funext w
  change g (r • w (clock * t)) = g (s⁻¹ • (w (clock * t) - 0))
  rw [hrs, sub_zero]

end SpontaneousStochasticity.Coverage
