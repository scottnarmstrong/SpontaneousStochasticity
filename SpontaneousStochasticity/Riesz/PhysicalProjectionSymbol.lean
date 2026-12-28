module

public import SpontaneousStochasticity.Riesz.MatrixMultiplier
public import SpontaneousStochasticity.Riesz.RealCoordinates
public import SpontaneousStochasticity.EuclideanProjection.FourierTests
import SpontaneousStochasticity.Riesz.PhysicalFourierTests
import SpontaneousStochasticity.EuclideanProjection.CompactTests
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # The Euclidean projection on transported spatial coordinates

The statement uses the coordinate pullback as an L² map. In this form
the Fourier values can be compared directly to sample Fourier integrals.
-/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory EuclideanProjection Homogenization
open scoped ENNReal FourierTransform

variable {d : ℕ}

/-- Take a spatial vector's complex coordinate and move it to the
Euclidean Fourier carrier by the measure-preserving coordinate map. -/
noncomputable def rieszSpatialCoordinatePullback (i : Fin d) :
    SpatialVectorL2 d →L[ℝ] ProjectionComplexL2 d :=
  (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℝ WithLp.ofLp
    (PiLp.volume_preserving_ofLp (Fin d))).toContinuousLinearMap.comp (rieszComplexCoordinate i)

/-- The coordinate transfer keeps the pointwise representative up to the
change of Euclidean coordinates. -/
theorem ae_rieszSpatialCoordinatePullback (i : Fin d) (F : SpatialVectorL2 d) :
    (⇑(rieszSpatialCoordinatePullback i F)) =ᵐ[volume] fun ξ => (F ξ.ofLp i : ℂ) :=
  (Lp.coeFn_compMeasurePreserving _ (PiLp.volume_preserving_ofLp (Fin d))).trans
    ((PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae_eq_comp
      (ae_rieszComplexCoordinate i F))

private theorem integral_coordinate_derivative_riesz (F : SpatialVectorL2 d) (i j : Fin d)
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hs : HasCompactSupport ψ) :
    Integrable (fun x => F x i * fderiv ℝ ψ x (basisVec j)) := by
  refine (memLp_projectionCoordinate F i).integrable_mul (q := (2 : ℝ≥0∞)) ?_
  exact (((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (hs.fderiv_apply (𝕜 := ℝ) _))

private theorem transported_projectionResidual_div_zero (F : SpatialVectorL2 d) :
    ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∑ i, ξ i • (𝓕 (rieszSpatialCoordinatePullback i (F - euclideanGradientProjection d F))) ξ = 0 := by
  let G := F - euclideanGradientProjection d F
  refine ae_frequency_identity_of_real_compact_tests (fun i x => G x i)
    (memLp_projectionCoordinate G) (fun i => rieszSpatialCoordinatePullback i G)
    (fun i => ae_rieszSpatialCoordinatePullback i G) id ?_
  intro ψ hψ hs
  rw [← integral_finsetSum]
  · exact integral_projectionResidual_div_eq_zero F ψ hψ hs
  · intro i _
    exact integral_coordinate_derivative_riesz G i i hψ hs

private theorem transported_projectedGradient_curl_zero (F : SpatialVectorL2 d) (i j : Fin d) :
    ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ξ j • (𝓕 (rieszSpatialCoordinatePullback i (euclideanGradientProjection d F))) ξ =
        ξ i • (𝓕 (rieszSpatialCoordinatePullback j (euclideanGradientProjection d F))) ξ := by
  let G := euclideanGradientProjection d F
  let k : Fin 2 → Fin d := ![j, i]
  let g : Fin 2 → Vec d → ℝ := ![(fun x => G x i), -(fun x => G x j)]
  let Q : Fin 2 → ProjectionComplexL2 d :=
    ![rieszSpatialCoordinatePullback i G, -(rieszSpatialCoordinatePullback j G)]
  have hg (b : Fin 2) : MemLp (g b) 2 volume := by
    fin_cases b
    · exact memLp_projectionCoordinate G i
    · exact (memLp_projectionCoordinate G j).neg
  have hQ (b : Fin 2) : (⇑(Q b)) =ᵐ[volume] fun ξ => (g b ξ.ofLp : ℂ) := by
    fin_cases b
    · exact ae_rieszSpatialCoordinatePullback i G
    · refine (Lp.coeFn_neg (rieszSpatialCoordinatePullback j G)).trans ?_
      filter_upwards [ae_rieszSpatialCoordinatePullback j G] with ξ hξ
      change -(rieszSpatialCoordinatePullback j G ξ) = (↑(-(G ξ.ofLp j)) : ℂ)
      rw [hξ, Complex.ofReal_neg]
  have htest (ψ : Vec d → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hs : HasCompactSupport ψ) :
      ∑ b, ∫ x, g b x * fderiv ℝ ψ x (basisVec (k b)) = 0 := by
    simp only [Fin.sum_univ_two, g, k, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.neg_apply, neg_mul, integral_neg, ← sub_eq_add_neg]
    rw [← integral_sub (integral_coordinate_derivative_riesz G i j hψ hs)
      (integral_coordinate_derivative_riesz G j i hψ hs)]
    exact integral_projectedGradient_curl_eq_zero F ψ hψ hs i j
  have h := ae_frequency_identity_of_real_compact_tests g hg Q hQ k htest
  filter_upwards [h, Lp.coeFn_neg (𝓕 (rieszSpatialCoordinatePullback j G))] with ξ hξ hneg
  have hFneg : 𝓕 (-(rieszSpatialCoordinatePullback j G)) =
      -(𝓕 (rieszSpatialCoordinatePullback j G)) :=
    map_neg (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ) _
  simpa only [Fin.sum_univ_two, k, Q, Matrix.cons_val_zero, Matrix.cons_val_one, hFneg,
    hneg, Pi.neg_apply, smul_neg, ← sub_eq_add_neg, sub_eq_zero] using hξ

/-- The Euclidean gradient projection has the positive gradient symbol on
the actual Fourier transforms of the transported coordinate classes. -/
theorem euclideanGradientProjection_physicalFourier (hd : 2 ≤ d) (F : SpatialVectorL2 d) :
    ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), ∀ i : Fin d,
      (𝓕 (rieszSpatialCoordinatePullback i (euclideanGradientProjection d F))) ξ =
        ∑ j : Fin d, (euclideanGradientSymbol ξ i j : ℂ) *
          (𝓕 (rieszSpatialCoordinatePullback j F)) ξ := by
  let G := euclideanGradientProjection d F
  let A (i : Fin d) : ProjectionComplexL2 d := 𝓕 (rieszSpatialCoordinatePullback i F)
  let B (i : Fin d) : ProjectionComplexL2 d := 𝓕 (rieszSpatialCoordinatePullback i G)
  have he (i : Fin d) :
      𝓕 (rieszSpatialCoordinatePullback i (F - G)) = A i - B i := by
    rw [map_sub]
    exact (Lp.fourierTransformₗᵢ _ ℂ).map_sub _ _
  have hdiv : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∑ i, (ξ i : ℂ) * A i ξ = ∑ i, (ξ i : ℂ) * B i ξ := by
    filter_upwards [transported_projectionResidual_div_zero F,
      ae_all_iff.2 (fun i => Lp.coeFn_sub (A i) (B i))] with ξ hξ hrep
    change (∑ i, ξ i • (𝓕 (rieszSpatialCoordinatePullback i (F - G))) ξ) = 0 at hξ
    simpa only [he, hrep, Pi.sub_apply, Complex.real_smul, mul_sub,
      Finset.sum_sub_distrib, sub_eq_zero] using hξ
  have : NeZero d := ⟨by omega⟩
  filter_upwards [hdiv, ae_all_iff.2 (fun i => ae_all_iff.2 fun j =>
    transported_projectedGradient_curl_zero F i j),
    (volume : Measure (EuclideanSpace ℝ (Fin d))).ae_ne 0] with ξ hξ hc hz i
  let N : ℂ := (↑(‖ξ‖ ^ 2) : ℂ)
  have hN : N ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))
  have hs : N = ∑ j : Fin d, (ξ j : ℂ) ^ 2 := by
    change ((‖ξ‖ ^ 2 : ℝ) : ℂ) = _
    exact_mod_cast EuclideanSpace.real_norm_sq_eq ξ
  have hmain : N * B i ξ = (ξ i : ℂ) * ∑ j : Fin d, (ξ j : ℂ) * A j ξ := by
    rw [hs, hξ, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hj : (ξ j : ℂ) * B i ξ = (ξ i : ℂ) * B j ξ := hc i j
    rw [sq, mul_assoc, hj]
    ring
  change B i ξ = ∑ j : Fin d, (euclideanGradientSymbol ξ i j : ℂ) * A j ξ
  apply mul_left_cancel₀ hN
  rw [hmain, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [euclideanGradientSymbol, Complex.ofReal_div, Complex.ofReal_mul]
  change _ = N * (((ξ i : ℂ) * (ξ j : ℂ) / N) * _)
  field_simp [hN]

end SpontaneousStochasticity.Riesz
