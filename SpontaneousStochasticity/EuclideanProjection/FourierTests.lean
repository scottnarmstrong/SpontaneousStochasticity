module

public import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Fourier transform of distributional first-order identities

Testing first derivatives in physical space yields multiplication by the
corresponding frequency coordinates almost everywhere.
-/

public section

namespace SpontaneousStochasticity.EuclideanProjection

open MeasureTheory FourierTransform
open scoped FourierTransform LineDeriv SchwartzMap InnerProductSpace Real

noncomputable section

/-- Scalar complex L² on the Euclidean Fourier domain. -/
abbrev ProjectionComplexL2 (d : ℕ) := Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))

private theorem integral_fourier_projection_derivative {d : ℕ}
    (f : ProjectionComplexL2 d) (v : EuclideanSpace ℝ (Fin d))
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ∫ x, (∂_{v} (𝓕 φ)) x * f x ∂volume =
      -(2 * (π : ℂ) * Complex.I) *
        ∫ ξ, φ ξ • (⟪ξ, v⟫_ℝ • (𝓕 f) ξ) ∂volume := by
  let ψ := SchwartzMap.smulLeftCLM ℂ (inner ℝ · v) φ
  have ht : (inner ℝ · v).HasTemperateGrowth := ((innerSL ℝ).flip v).hasTemperateGrowth
  have hdual := congrArg (fun T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) => T ψ)
    (Lp.fourier_toTemperedDistribution_eq f)
  rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply] at hdual
  rw [SchwartzMap.lineDerivOp_fourier_eq, fourier_smul]
  let c : ℂ := -(2 * (π : ℂ) * Complex.I)
  change (∫ x, (c * (𝓕 ψ) x) * f x ∂volume) =
    c * ∫ ξ, φ ξ • (⟪ξ, v⟫_ℝ • (𝓕 f) ξ) ∂volume
  simp_rw [mul_assoc c, integral_const_mul]
  congr 1
  simp only [smul_eq_mul] at hdual
  refine hdual.trans ?_
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  change ψ x * (𝓕 f) x = φ x • (⟪x, v⟫_ℝ • (𝓕 f) x)
  rw [show ψ x = ⟪x, v⟫_ℝ • φ x from congrFun (SchwartzMap.smulLeftCLM_apply ht φ) x]
  simp only [Complex.real_smul, smul_eq_mul]
  ring

/-- A distributional sum of directional derivatives vanishes precisely in
the required direction on Fourier coordinates. -/
theorem ae_sum_inner_smul_fourier_eq_zero {d : ℕ} {ι : Type*} [Fintype ι]
    (G : ι → ProjectionComplexL2 d) (v : ι → EuclideanSpace ℝ (Fin d))
    (h : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      ∑ i, ∫ x, (∂_{v i} φ) x * G i x ∂volume = 0) :
    ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∑ i, ⟪ξ, v i⟫_ℝ • (𝓕 (G i)) ξ = 0 := by
  let F (i : ι) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
    ⟪ξ, v i⟫_ℝ • (𝓕 (G i)) ξ
  have hloc (i : ι) : LocallyIntegrable (F i) volume :=
    ((Lp.memLp (𝓕 (G i))).locallyIntegrable (by norm_num)).continuous_smul
      ((innerSL ℝ).flip (v i)).continuous
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (locallyIntegrable_finsetSum Finset.univ fun i _ => hloc i)
  intro φ hφ hc
  let ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    (hc.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hφ)
  have he := h (𝓕 ψ)
  simp_rw [integral_fourier_projection_derivative, ← Finset.mul_sum] at he
  have hconst : -(2 * (π : ℂ) * Complex.I) ≠ 0 := by
    exact neg_ne_zero.mpr (mul_ne_zero
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  have hs : ∑ i, ∫ ξ, ψ ξ • F i ξ ∂volume = 0 :=
    (mul_eq_zero.mp he).resolve_left hconst
  calc
    (∫ ξ, φ ξ • ∑ i, F i ξ ∂volume) =
        ∫ ξ, ∑ i, ψ ξ • F i ξ ∂volume := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun ξ => ?_
      change φ ξ • (∑ i, F i ξ) = ∑ i, ψ ξ • F i ξ
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rfl
    _ = ∑ i, ∫ ξ, ψ ξ • F i ξ ∂volume := by
      apply integral_finsetSum
      intro i _
      exact (hloc i).integrable_smul_left_of_hasCompactSupport
        (Complex.ofRealCLM.continuous.comp hφ.continuous) (hc.comp_left Complex.ofReal_zero)
    _ = 0 := hs

end

end SpontaneousStochasticity.EuclideanProjection
