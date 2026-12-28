module

public import SpontaneousStochasticity.PathResults.Interfaces.Response
import SpontaneousStochasticity.PathResults.GreenVariation.Complex
import SpontaneousStochasticity.PathResults.GreenVariation.Good
import SpontaneousStochasticity.PathResults.GreenVariation.Scales
import SpontaneousStochasticity.Sharp.Elliptic.WaveBounds
import Algsuperdiff.Section5.Support.VecGauge

/-! # The uniform elliptic first variation in Lemma 9.8 -/

public section

namespace SpontaneousStochasticity.PathResults.GreenVariation

open Homogenization MeasureTheory Set Gauss Viscous Sharp Sharp.Elliptic
open scoped ENNReal NNReal

variable {d : ℕ}

open Algsuperdiff.Section5.Support

private theorem speed_bound {T C ℓ : ℝ} {v : Vec d} (h : ‖v‖ ≤ T * Real.sqrt ℓ)
    (hC : Real.sqrt d * T ≤ C) : euclideanNorm v ≤ C * Real.sqrt ℓ := by
  have he := euclideanDist_eq_vecNorm v 0
  rw [euclideanDist, sub_zero] at he
  rw [he]
  refine (vecNorm_le_sqrt_dim_mul_norm v).trans ?_
  exact (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _))

/-- Lemma 9.8, Step 2. On a common event the complex Green difference
paired against two Dirichlet Laplacians has leading term twice the
velocity derivative, with a uniform error of order square root of the
disorder times the logarithmic factor. -/
theorem greenVariation (hgreen : greenCubeStmt) (hop : greenOperatorStmt) :
    greenVariationStmt := by
  intro d hd c hc A hA
  obtain ⟨g, R, T, K, hR, hT, hK, hgood⟩ := good_samples hgreen d hd c hc A hA
  obtain ⟨C, hC, hpair⟩ := complex_variation hop d hd R hR.le
  let F := 2 + R + (17 : ℝ)^d
  let D := C * T * K * (81*A)^(d+3)
  let M := max F (max (Real.sqrt d * T) D)
  have hFM : F ≤ M := le_max_left _ _
  have hTM : Real.sqrt d * T ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hDM : D ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨g, M, lt_of_lt_of_le (by dsimp [F]; positivity) hFM, ?_⟩
  intro γ hγ P hP hg t ht r hr a ν hν m hm Q ℓ
  obtain ⟨hside, E, hEm, hEt, hE⟩ := hgood γ hg hγ.2 P hP t ht hr ν hν m hm
  refine ⟨E, hEm, hEt.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hFM (by positivity))), ?_⟩
  intro j hj
  obtain ⟨h, hn⟩ := hE j hj
  refine ⟨fun x hx => speed_bound (h.speed x hx) hTM, ?_⟩
  intro G G' hG hG' f w hf hw B Z
  obtain ⟨hi, hi', hb⟩ := hpair hg j m ν _ a _ _ h hn G G' hG hG' f w hf hw
  refine ⟨hi, hi', hb.trans ((final_scale d hγ.1 (zero_lt_one.trans_le h.side)
    hC hT hK hside).trans ?_)⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDM (Real.sqrt_nonneg _))
    (Real.rpow_nonneg (gaussianLogScale_pos γ).le _)

end SpontaneousStochasticity.PathResults.GreenVariation

namespace SpontaneousStochasticity.PathResults

export GreenVariation (greenVariation)

end SpontaneousStochasticity.PathResults
