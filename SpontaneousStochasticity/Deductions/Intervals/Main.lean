module

public import SpontaneousStochasticity.Deductions.Interfaces
public import SpontaneousStochasticity.PathResults.Interfaces.Laws
import SpontaneousStochasticity.Deductions.Intervals.Sum
import SpontaneousStochasticity.Gauss.SmallBalls
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import SpontaneousStochasticity.Gauss.Observations
import SpontaneousStochasticity.Fit.MatchedGaussian
import SpontaneousStochasticity.Sharp.Dyadic.Gaussian

/-! # Gaussian approximation at positive viscosity on the normalized scale -/

public section

namespace SpontaneousStochasticity.Deductions.Intervals

open Homogenization MeasureTheory MarkovProcess Set Viscous Sharp Sharp.Dyadic Gauss PathResults
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal NNReal BoundedContinuousFunction

noncomputable section

private theorem large_order {γ p : ℝ} (hγ : 0 < γ)
    (hp : γ⁻¹ * (gaussianLogScale γ)⁻¹^8 < p) :
    1 ≤ gaussianError γ p := by
  let ℓ := gaussianLogScale γ
  have hl := gaussianLogScale_pos γ
  have hh : 1 ≤ γ*ℓ^8*p := by
    have hh := hp.le
    rw [show γ⁻¹*ℓ⁻¹^8 = 1/(γ*ℓ^8) by field_simp] at hh
    exact (div_le_iff₀ (by positivity)).mp hh |>.trans_eq (by ring)
  have he : 1 ≤ ℓ^8*(γ*(p+ℓ)) := by
    nlinarith only [hh,show 0 ≤ γ*ℓ^9 by positivity]
  unfold gaussianError
  rw [← Real.sqrt_sq (pow_nonneg hl.le 4), ← Real.sqrt_mul (sq_nonneg _), ← pow_mul]
  exact Real.one_le_sqrt.mpr (by simpa using he)

/-- Proposition 2.10 at positive viscosity on the normalized time scale.
The probability event controls all bounded Lipschitz tests and all closed
balls simultaneously. -/
theorem unitGaussian (diffusive : diffusiveCubesStmt) (point : pointwiseComparisonStmt)
    (images : dirichletHeatStmt) (laws : viscousLawsStmt) : unitGaussianStmt := by
  intro d hd
  obtain ⟨Cd,hCd,hball⟩ := gaussian_closedBall_bound d
  refine ⟨Cd,hCd,?_⟩
  intro cstar hc
  obtain ⟨g,A,D,hA,hD,hevent⟩ := comparison_event diffusive d hd cstar hc
  obtain ⟨B,hB,hSum⟩ := sum_intervals point images laws d hd A D hA hD
  let U := max B 2
  have hU : 0 < U := hB.trans_le (le_max_left _ _)
  let C := max U (Cd*U^((d:ℝ)/(d+1)))
  have hUC : U ≤ C := le_max_left _ _
  refine ⟨g,C,hU.trans_le hUC,?_⟩
  intro γ hγ P hP hg t ht hm p hp ν hν
  let e := gaussianError γ p
  let R := inviscidSpreadingLength hg hc t
  let a := R^2 / (t:ℝ)
  have hR : 0 < R := zero_lt_one.trans_le (by simpa only [zpow_zero] using hm.1)
  have ht' : 0 < (t:ℝ) := ht
  have ha : 0 < a := by unfold a; positivity
  have he : 0 < e := by
    have := gaussianLogScale_pos γ
    have := hγ.1
    unfold e gaussianError
    positivity
  have improve (μ : ProbabilityMeasure (Vec d))
      (h : boundedLipschitzDist μ (normal d) ≤ U*e) : gaussianBounds Cd C e μ := by
    refine ⟨h.trans (mul_le_mul_of_nonneg_right hUC he.le),?_⟩
    intro r hr y
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    apply ENNReal.ofReal_le_ofReal
    have hb := hball (a := 1) he hU μ (by rw [Real.rpow_one]; exact h) r hr y
    rw [one_mul] at hb
    exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (Real.rpow_nonneg he.le _)))
  by_cases hsmall : p ≤ γ⁻¹ * (gaussianLogScale γ)⁻¹^8
  · obtain ⟨J,hJ,hJl,hall,E,hE,hmE,hprob,hgood⟩ :=
      hevent γ hγ P hP t ht hm p hp hsmall ν hν
    refine ⟨E,hE,hmE,hprob,?_⟩
    intro j hj
    apply improve
    have H := hSum γ hg ⟨j,hE hj⟩ ν t ht R a p hR ha (div_mul_cancel₀ _ ht'.ne') hp
      J hJ hJl hall (hgood j hj)
    refine csSup_le ⟨0,0,0,le_rfl,by simp,by simp,by simp⟩ ?_
    rintro _ ⟨f,M,hM,hfM,hl,rfl⟩
    have hf₁ : ‖f‖ ≤ 1 := (le_add_of_nonneg_right hM).trans hfM
    have hM₁ : M ≤ 1 := (le_add_of_nonneg_left (norm_nonneg f)).trans hfM
    have hLip (x y : Vec d) := (hl x y).trans
      (mul_le_of_le_one_left (euclideanNorm_nonneg _) hM₁)
    have hbound (x : Vec d) : |rescale R f x| ≤ 1 :=
      (f.norm_coe_le_norm (R⁻¹ • x)).trans hf₁
    have h := H (rescale R f) hbound (rescale_lip hR f hLip)
    rw [gaussian_integral_rescaledTimeLaw, normal_integral hR]
    unfold transition at h
    rw [Real.toNNReal_coe] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he.le)
  · refine ⟨OmegaReg d γ,Subset.rfl,Model.omegaReg_measurableSet γ,?_,?_⟩
    · rw [Model.omegaReg_measure_eq_one P hP]
      exact ENNReal.ofReal_le_one.mpr (sub_le_self _ (Real.exp_nonneg _))
    intro j hj
    apply improve
    exact (Fit.fit_boundedLipschitzDist_le_two _ _).trans
      ((le_max_right _ _).trans (le_mul_of_one_le_right hU.le (large_order hγ.1 (lt_of_not_ge hsmall))))

end

end SpontaneousStochasticity.Deductions.Intervals
