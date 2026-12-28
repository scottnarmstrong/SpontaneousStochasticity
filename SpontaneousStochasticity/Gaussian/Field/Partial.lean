module

public import SpontaneousStochasticity.Gaussian.Field.Smoothing
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Antisymmetrized sheet paths and their smooth partial sums -/

public section

namespace SpontaneousStochasticity.Gaussian

open Filter Homogenization MeasureTheory
open scoped ENNReal Topology

variable {d : ℕ}

private theorem locallyIntegrable_gaussianSheetCoeff (r : gaussianBasisIndex d) :
    LocallyIntegrable (gaussianSheetCoeff r) volume := by
  refine locallyIntegrable_iff.2 fun K hK => ?_
  obtain ⟨R, hR⟩ := exists_subset_gaussianSheetBox hK
  refine IntegrableOn.mono_set ?_ hR
  exact ((Lp.memLp (gaussianSheetCoeffLp d R r)).integrable (by norm_num)).congr
    (gaussianSheetCoeffLp_ae d R r)

/-- Scalar antisymmetrized sheet partial sum, with the supplied amplitude. -/
@[expose] noncomputable def gaussianSkewSheetPartial (a : ℝ) (i k : Fin d)
    (s : Finset (gaussianBasisIndex d)) (ω : GaussianNoiseIndex d → ℝ) (w : Vec d) : ℝ :=
  ∑ r ∈ s, (a / Real.sqrt 2 * (ω (i, k, r) - ω (k, i, r))) * gaussianSheetCoeff r w

theorem locallyIntegrable_gaussianSkewSheetPartial (a : ℝ) (i k : Fin d)
    (s : Finset (gaussianBasisIndex d)) (ω : GaussianNoiseIndex d → ℝ) :
    LocallyIntegrable (gaussianSkewSheetPartial a i k s ω) volume := by
  refine locallyIntegrable_iff.2 fun K hK => ?_
  exact integrable_finsetSum s fun r _ =>
    ((locallyIntegrable_gaussianSheetCoeff r).integrableOn_isCompact hK).const_mul _

/-- Antisymmetrized sheet limit at amplitude `a`. -/
@[expose] noncomputable def gaussianSkewSheetPath (a : ℝ) (i k : Fin d)
    (ω : GaussianNoiseIndex d → ℝ) (w : Vec d) : ℝ :=
  a / Real.sqrt 2 * (gaussianSheetPath i k ω w - gaussianSheetPath k i ω w)

theorem locallyIntegrable_gaussianSkewSheetPath {ω : GaussianNoiseIndex d → ℝ}
    (hω : ω ∈ gaussianSheetGood d) (a : ℝ) (i k : Fin d) :
    LocallyIntegrable (gaussianSkewSheetPath a i k ω) volume := by
  refine locallyIntegrable_iff.2 fun K hK => ?_
  exact (((locallyIntegrable_gaussianSheetPath hω i k).integrableOn_isCompact hK).sub
    ((locallyIntegrable_gaussianSheetPath hω k i).integrableOn_isCompact hK)).const_mul _

private theorem gaussianSkewSheetPartialLp_ae (R : ℕ) (a : ℝ) (i k : Fin d)
    (s : Finset (gaussianBasisIndex d)) (ω : GaussianNoiseIndex d → ℝ) :
    ((a / Real.sqrt 2) • (gaussianSheetPartial R i k s ω - gaussianSheetPartial R k i s ω) :
      GaussianSheetL2 d R) =ᵐ[(volume : Measure (Vec d)).restrict (gaussianSheetBox d R)]
        gaussianSkewSheetPartial a i k s ω := by
  have he (r : gaussianBasisIndex d) :
      (a / Real.sqrt 2) •
          (ω (i, k, r) • gaussianSheetCoeffLp d R r -
            ω (k, i, r) • gaussianSheetCoeffLp d R r) =
        (a / Real.sqrt 2 * (ω (i, k, r) - ω (k, i, r))) • gaussianSheetCoeffLp d R r := by
    rw [← sub_smul, smul_smul]
  simp only [gaussianSheetPartial, ← Finset.sum_sub_distrib, Finset.smul_sum, he]
  refine (Lp.coeFn_fun_finsetSum s _).trans ?_
  filter_upwards [eventuallyEq_sum (s := s) fun r _ =>
    (Lp.coeFn_smul (a / Real.sqrt 2 * (ω (i, k, r) - ω (k, i, r)))
      (gaussianSheetCoeffLp d R r)).trans ((gaussianSheetCoeffLp_ae d R r).fun_comp
      (fun z : ℝ => (a / Real.sqrt 2 * (ω (i, k, r) - ω (k, i, r))) * z))]
    with w hw
  simpa only [Finset.sum_apply, Function.comp_def, gaussianSkewSheetPartial] using hw

private theorem gaussianSkewSheetPathLp_ae {ω : GaussianNoiseIndex d → ℝ}
    (hω : ω ∈ gaussianSheetGood d) (R : ℕ) (a : ℝ) (i k : Fin d) :
    ((a / Real.sqrt 2) • (gaussianSheetBoxLimit R i k ω - gaussianSheetBoxLimit R k i ω) :
      GaussianSheetL2 d R) =ᵐ[(volume : Measure (Vec d)).restrict (gaussianSheetBox d R)]
        gaussianSkewSheetPath a i k ω := by
  filter_upwards [Lp.coeFn_smul (a / Real.sqrt 2)
    (gaussianSheetBoxLimit R i k ω - gaussianSheetBoxLimit R k i ω),
    Lp.coeFn_sub (gaussianSheetBoxLimit R i k ω) (gaussianSheetBoxLimit R k i ω),
    gaussianSheetPath_ae hω R i k, gaussianSheetPath_ae hω R k i] with w h₁ h₂ h₃ h₄
  simp only [gaussianSkewSheetPath, h₁, h₂, h₃, h₄, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]

/-- On the common good set, smoothing the antisymmetric subsequence converges locally uniformly. -/
theorem tendstoLocallyUniformly_gaussianSkewSheet {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Vec d → E}
    (hcp : HasCompactSupport p) (hp : Continuous p)
    {ω : GaussianNoiseIndex d → ℝ} (hω : ω ∈ gaussianSheetGood d)
    (a : ℝ) (i k : Fin d) :
    TendstoLocallyUniformly
      (fun n => gaussianSheetSmooth p
        (gaussianSkewSheetPartial a i k (gaussianSheetSubsequencePrefix d n) ω))
      (gaussianSheetSmooth p (gaussianSkewSheetPath a i k ω)) atTop := by
  refine tendstoLocallyUniformly_gaussianSheetSmooth hcp hp
    (fun n => locallyIntegrable_gaussianSkewSheetPartial a i k _ ω)
    (locallyIntegrable_gaussianSkewSheetPath hω a i k) fun R => ?_
  refine ⟨fun n => _,
    (a / Real.sqrt 2) • (gaussianSheetBoxLimit R i k ω - gaussianSheetBoxLimit R k i ω),
    fun n => gaussianSkewSheetPartialLp_ae R a i k _ ω,
    gaussianSkewSheetPathLp_ae hω R a i k, ?_⟩
  exact ((hω R i k).sub (hω R k i)).const_smul _

/-- Smoothing a finite partial sum is a finite sum of smoothed basis coefficients. -/
theorem gaussianSheetSmooth_skewPartial {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Vec d → E}
    (hcp : HasCompactSupport p) (hp : Continuous p) (a : ℝ) (i k : Fin d)
    (s : Finset (gaussianBasisIndex d)) (ω : GaussianNoiseIndex d → ℝ) (x : Vec d) :
    gaussianSheetSmooth p (gaussianSkewSheetPartial a i k s ω) x =
      ∑ r ∈ s, (a / Real.sqrt 2 * (ω (i, k, r) - ω (k, i, r))) •
        gaussianSheetSmooth p (gaussianSheetCoeff r) x := by
  simp only [gaussianSheetSmooth, gaussianSkewSheetPartial, Finset.sum_smul]
  rw [integral_finsetSum s (f := fun r w =>
    ((a / Real.sqrt 2 * (ω (i, k, r) - ω (k, i, r))) * gaussianSheetCoeff r w) • p (x - w))
    (fun r _ => ?_)]
  · exact Finset.sum_congr rfl fun r _ => by simp only [mul_smul, integral_smul]
  · let c := a / Real.sqrt 2 * (ω (i, k, r) - ω (k, i, r))
    have hI : Integrable (fun w => c • (gaussianSheetCoeff r w • p (x - w))) volume :=
      (integrable_gaussianSheetSmooth hcp hp (locallyIntegrable_gaussianSheetCoeff r) x).smul c
    simpa only [smul_smul, c] using hI

theorem gaussianSheetSmooth_skewPath_skew {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Vec d → E) (a : ℝ) (i k : Fin d)
    (ω : GaussianNoiseIndex d → ℝ) (x : Vec d) :
    gaussianSheetSmooth p (gaussianSkewSheetPath a i k ω) x =
      -gaussianSheetSmooth p (gaussianSkewSheetPath a k i ω) x := by
  simp only [gaussianSheetSmooth, gaussianSkewSheetPath, ← integral_neg, ← neg_smul, ← mul_neg,
    neg_sub]

end SpontaneousStochasticity.Gaussian
