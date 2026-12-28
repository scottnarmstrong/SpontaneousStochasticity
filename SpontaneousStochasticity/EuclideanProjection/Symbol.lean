module

public import SpontaneousStochasticity.EuclideanProjection.Extension
public import SpontaneousStochasticity.EuclideanProjection.FourierBridge
import SpontaneousStochasticity.EuclideanProjection.CompactTests

/-!
# Fourier symbol of the whole-space Euclidean gradient projection

The Fourier transform of the projected field is parallel to each nonzero
frequency. The residual is orthogonal to that frequency, which gives the
matrix symbol of the projection.
-/

public section

namespace SpontaneousStochasticity.EuclideanProjection

open Homogenization MeasureTheory Filter
open scoped ENNReal

noncomputable section

/-- The matrix symbol `ξ ξᵀ / |ξ|²` of the Euclidean gradient projection. -/
@[expose] def euclideanGradientSymbol {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j => ξ i * ξ j / ‖ξ‖ ^ 2

/-- The symbol is zero at the zero frequency. -/
theorem euclideanGradientSymbol_zero (d : ℕ) :
    euclideanGradientSymbol (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext i j
  simp [euclideanGradientSymbol]

private theorem fourier_projectionResidual_div_eq_zero {d : ℕ} (f : SpatialVectorL2 d) :
    ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∑ i, ξ i • projectionFourierCoordinate (f - euclideanGradientProjection d f) i ξ = 0 := by
  let r := f - euclideanGradientProjection d f
  refine ae_sum_coordinate_smul_fourier_eq_zero (fun i x => r x i)
    (memLp_projectionCoordinate r) id ?_
  intro φ hφ hc
  change ∑ i, ∫ x, r x i * fderiv ℝ φ x (basisVec i) ∂volume = 0
  rw [← integral_finsetSum]
  · exact integral_projectionResidual_div_eq_zero f φ hφ hc
  · intro i _
    exact (memLp_projectionCoordinate r i).integrable_mul (q := (2 : ℝ≥0∞))
      (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hc.fderiv_apply (𝕜 := ℝ) _))

private theorem fourier_projectedGradient_curl_eq_zero {d : ℕ} (f : SpatialVectorL2 d)
    (i j : Fin d) :
    ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ξ j • projectionFourierCoordinate (euclideanGradientProjection d f) i ξ =
        ξ i • projectionFourierCoordinate (euclideanGradientProjection d f) j ξ := by
  let P := euclideanGradientProjection d f
  let k : Fin 2 → Fin d := ![j, i]
  let g : Fin 2 → Vec d → ℝ := ![(fun x => P x i), -(fun x => P x j)]
  have hg (b : Fin 2) : MemLp (g b) 2 volume := by
    fin_cases b
    · exact memLp_projectionCoordinate P i
    · exact (memLp_projectionCoordinate P j).neg
  have hc : ∀ (φ : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∑ b, ∫ x, g b x * fderiv ℝ φ x (basisVec (k b)) ∂volume = 0 := by
    intro φ hφ hs
    have hInt (i j : Fin d) :
        Integrable (fun x => P x i * fderiv ℝ φ x (basisVec j)) volume :=
      (memLp_projectionCoordinate P i).integrable_mul (q := (2 : ℝ≥0∞))
        (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
          (hs.fderiv_apply (𝕜 := ℝ) _))
    simp only [Fin.sum_univ_two, g, k, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.neg_apply, neg_mul, integral_neg, ← sub_eq_add_neg]
    rw [← integral_sub (hInt i j) (hInt j i)]
    exact integral_projectedGradient_curl_eq_zero f φ hφ hs i j
  have hneg : projectionScalarFourier (g 1) (hg 1) = -projectionFourierCoordinate P j := by
    have hz : projectionScalarFourier (0 : Vec d → ℝ) MemLp.zero = 0 := by
      exact projectionScalarFourier_zero
    have hp := projectionScalarFourier_sub (g := (0 : Vec d → ℝ))
      (h := fun x => P x j) MemLp.zero (memLp_projectionCoordinate P j)
    change projectionScalarFourier (-(fun x => P x j)) (memLp_projectionCoordinate P j).neg =
      -projectionFourierCoordinate P j
    simpa only [zero_sub, hz, projectionFourierCoordinate] using hp
  have hfreq := ae_sum_coordinate_smul_fourier_eq_zero g hg k hc
  filter_upwards [hfreq, Lp.coeFn_neg (projectionFourierCoordinate P j)] with ξ hξ hrep
  simp only [Fin.sum_univ_two, k, Matrix.cons_val_zero, Matrix.cons_val_one,
    hneg, hrep, Pi.neg_apply, smul_neg, ← sub_eq_add_neg, sub_eq_zero] at hξ
  exact hξ

/-- On L², the exhausted Dirichlet projection is the Euclidean Fourier multiplier
with symbol `ξ ξᵀ / |ξ|²`. A single spatial null set suffices for all coordinates. -/
theorem euclideanGradientProjection_fourier {d : ℕ} (hd : 2 ≤ d) (f : SpatialVectorL2 d) :
    ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), ∀ i : Fin d,
      projectionFourierCoordinate (euclideanGradientProjection d f) i ξ =
        ∑ j : Fin d, (euclideanGradientSymbol ξ i j : ℂ) * projectionFourierCoordinate f j ξ := by
  have : NeZero d := ⟨by omega⟩
  let P := euclideanGradientProjection d f
  have hae (i : Fin d) :
      ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        projectionFourierCoordinate (f - P) i ξ =
          projectionFourierCoordinate f i ξ - projectionFourierCoordinate P i ξ := by
    rw [projectionFourierCoordinate_sub]
    exact Lp.coeFn_sub _ _
  filter_upwards [fourier_projectionResidual_div_eq_zero f,
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      fourier_projectedGradient_curl_eq_zero f i j,
    Filter.eventually_all.mpr hae, (volume : Measure (EuclideanSpace ℝ (Fin d))).ae_ne 0]
    with ξ hdiv hcurl hsub hξ i
  change (∑ j, ξ j • projectionFourierCoordinate (f - P) j ξ) = 0 at hdiv
  simp only [hsub, Complex.real_smul, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at hdiv
  have hden : ((‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr hξ))
  let N : ℂ := ((‖ξ‖ ^ 2 : ℝ) : ℂ)
  have hN : N = ∑ j : Fin d, (ξ j : ℂ) ^ 2 := by
    change ((‖ξ‖ ^ 2 : ℝ) : ℂ) = _
    exact_mod_cast EuclideanSpace.real_norm_sq_eq ξ
  have hprod :
      N * projectionFourierCoordinate P i ξ =
        (ξ i : ℂ) * ∑ j : Fin d, (ξ j : ℂ) * projectionFourierCoordinate f j ξ := by
    rw [hN, hdiv, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hj := hcurl i j
    simp only [Complex.real_smul] at hj
    rw [sq, mul_assoc, hj]
    ring
  change projectionFourierCoordinate P i ξ =
    ∑ j : Fin d, (euclideanGradientSymbol ξ i j : ℂ) * projectionFourierCoordinate f j ξ
  apply mul_left_cancel₀ hden
  change N * _ = N * _
  rw [hprod, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [euclideanGradientSymbol, Complex.ofReal_div, Complex.ofReal_mul]
  change _ = N * (((ξ i : ℂ) * (ξ j : ℂ) / N) * _)
  field_simp [show N ≠ 0 from hden]

/-- Every time slice of the projected scalar gradient has the Euclidean Fourier symbol. -/
theorem projectScalarGradient_fourier {d : ℕ} (hd : 2 ≤ d) (grad : ScalarGradient d) (t : ℝ) :
    ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), ∀ i : Fin d,
      projectionFourierCoordinate ((projectScalarGradient grad).val t) i ξ =
        ∑ j : Fin d, (euclideanGradientSymbol ξ i j : ℂ) *
          projectionFourierCoordinate (grad.val t) j ξ :=
  euclideanGradientProjection_fourier hd (grad.val t)

end

end SpontaneousStochasticity.EuclideanProjection
