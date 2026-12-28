module

public import Algsuperdiff.Section3.Provider.Besov.PerScaleDefect
public import Algsuperdiff.Section3.Provider.Besov.SmallScaleTail
import Homogenization.Besov.Duality.ProjectedPairing.Integrability
import Homogenization.Book.Ch04.Theorems.CanonicalSolutions.AverageIdentities
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! # Mean gradient against its descendant-tile average -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization Homogenization.Book MeasureTheory
open Homogenization.Book.Ch05.Section53
open Algsuperdiff.Section3.Provider.Besov

private theorem finiteCutoff_sq_descendantsAverage_le {d : ℕ} (Q : TriadicCube d)
    (j : ℕ) (f : TriadicCube d → ℝ) :
    (descendantsAverage Q j f) ^ 2 ≤ descendantsAverage Q j (fun R => f R ^ 2) := by
  let T := descendantsAtDepth Q j
  let N := (T.card : ℝ)
  have hN : 0 < N := by
    dsimp only [N, T]
    exact_mod_cast (descendantsAtDepth_nonempty Q j).card_pos
  have hc := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hc
  change (N⁻¹ * ∑ R ∈ T, f R) ^ 2 ≤ N⁻¹ * ∑ R ∈ T, f R ^ 2
  rw [mul_pow]
  calc
    _ ≤ (N⁻¹) ^ 2 * (N * ∑ R ∈ T, f R ^ 2) := mul_le_mul_of_nonneg_left hc (sq_nonneg _)
    _ = _ := by field_simp [hN.ne']

private theorem finiteCutoff_vecNormSq_descendantsAverage_le {d : ℕ} (Q : TriadicCube d)
    (j : ℕ) (f : TriadicCube d → Vec d) :
    vecNormSq (fun i => descendantsAverage Q j (fun R => f R i)) ≤
      descendantsAverage Q j (fun R => vecNormSq (f R)) := by
  unfold vecNormSq vecDot
  calc
    _ ≤ ∑ i : Fin d, descendantsAverage Q j (fun R => f R i * f R i) := by
      exact Finset.sum_le_sum (fun i _ => by
        simpa only [pow_two] using finiteCutoff_sq_descendantsAverage_le Q j (fun R => f R i))
    _ = _ := by
      dsimp only [descendantsAverage]
      rw [← Finset.mul_sum, Finset.sum_comm]

/-- The spatial average of the parent optimizer gradient is the average
of its gradient averages on the whole descendant tiling. -/
theorem finiteCutoff_parent_gradient_eq_tile_average {d : ℕ} [NeZero d] (a : RegCoeffField d)
    (ha : Ch04.AELocallyUniformlyEllipticField a) (Q : TriadicCube d) (j : ℕ) (p q : Vec d) :
    coarseScaleSeparation a ha Q p q =
      fun i => descendantsAverage Q j
        (fun R => Ch04.canonicalScalarResponseGradientAverageCubeSet Q R p q a.toFun i) := by
  let F := Ch04.triadicCoeffFamilyOfAELocallyUniformlyEllipticField a ha
  let g := JUpperBoundWeakNorms.canonicalMaximizerGradientOnCube Q (F.coeffOn Q) p q
  have hself : Q ∈ descendantsAtDepth Q 0 := by simp
  have hR (R : TriadicCube d) {k : ℕ} (hR : R ∈ descendantsAtDepth Q k) :
      Ch04.canonicalScalarResponseGradientAverageCubeSet Q R p q a.toFun = cubeAverageVec R g :=
    Ch04.canonicalScalarResponseGradientAverageCubeSet_eq_cubeAverageVec_canonicalMaximizer a ha hR p q
  have hLp := JUpperBoundWeakNorms.canonicalMaximizerGradientOnCube_memLp_descendant Q Q
    (F.coeffOn Q) hself p q
  funext i
  have hInt : IntegrableOn (fun x => g x i) (cubeSet Q) volume :=
    integrableOn_of_integrable_normalizedCubeMeasure Q ((hLp.eval i).integrable (by norm_num))
  rw [coarseScaleSeparation_eq_canonicalScalarResponseGradientAverageCubeSet a ha Q p q, hR Q hself]
  change cubeAverage Q (fun x => g x i) = _
  rw [cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn Q j _ hInt]
  dsimp only [descendantsAverage]
  congr 1
  apply Finset.sum_congr rfl
  intro R hmem
  rw [hR R hmem]
  rfl

/-- Jensen on the partition and ABK's energy identity bound the difference of
the parent optimizer mean and the average of the child optimizer means. -/
theorem finiteCutoff_mean_gradient_subcubes {d : ℕ} [NeZero d] (a : RegCoeffField d)
    (ha : Ch04.AELocallyUniformlyEllipticField a) (Q : TriadicCube d) (j : ℕ) (p q : Vec d) :
    let F := Ch04.triadicCoeffFamilyOfAELocallyUniformlyEllipticField a ha
    let ζ := fun R => coarseScaleSeparation a ha R p q
    vecNormSq (ζ Q - (fun i => descendantsAverage Q j (fun R => ζ R i))) ≤
      2 * Ch02.maxDescendantSigmaStarInvMatrixNormAtScale Q (Q.scale - (j : ℤ)) F *
        JUpperBoundWeakNorms.responseJPartitionDefectOnFamilyAtDepth F Q j p q := by
  intro F ζ
  let f (R : TriadicCube d) :=
    Ch04.canonicalScalarResponseGradientAverageCubeSet Q R p q a.toFun - ζ R
  have h : ζ Q - (fun i => descendantsAverage Q j (fun R => ζ R i)) =
      fun i => descendantsAverage Q j (fun R => f R i) := by
    funext i
    change ζ Q i - _ = _
    rw [show ζ Q = fun i => descendantsAverage Q j
      (fun R => Ch04.canonicalScalarResponseGradientAverageCubeSet Q R p q a.toFun i) from
        finiteCutoff_parent_gradient_eq_tile_average a ha Q j p q]
    simp only [descendantsAverage, f, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]
  rw [h]
  exact (finiteCutoff_vecNormSq_descendantsAverage_le Q j f).trans
    (descendantsAverage_coarseScaleSeparationDeviationSq_le_maxSigmaStarInv a ha Q j p q)

/-- The one-cube gradient bound from the maximizer energy at depth zero. -/
theorem finiteCutoff_mean_gradient_sq_le_response {d : ℕ} [NeZero d] (a : RegCoeffField d)
    (ha : Ch04.AELocallyUniformlyEllipticField a) (Q : TriadicCube d) (p q : Vec d) :
    vecNormSq (coarseScaleSeparation a ha Q p q) ≤
      2 * Ch02.coarseSigmaStarInvMatrixNorm Q
        (Ch04.triadicCoeffFamilyOfAELocallyUniformlyEllipticField a ha) *
        Ch04.restrictionResponseJObservableCubeSet Q p q a := by
  have h := descendantsAverage_gradientAverageSq_le_maxSigmaStarInv a ha Q 0 p q
  rw [maximizerEnergyL2NormSq_eq_two_mul_restrictionResponseJObservableCubeSet] at h
  simp only [descendantsAverage, descendantsAtDepth_zero, Finset.card_singleton, Nat.cast_one,
    inv_one, Finset.sum_singleton, one_mul, Nat.cast_zero, sub_zero] at h
  rw [← coarseScaleSeparation_eq_canonicalScalarResponseGradientAverageCubeSet a ha Q p q] at h
  rw [Ch02.maxDescendantSigmaStarInvMatrixNormAtScale, descendantsAtScale_self] at h
  have hs : ∀ f : TriadicCube d → ℝ, Ch02.finsetSupReal {Q} f = f Q := by
    intro f
    simp [Ch02.finsetSupReal]
  rw [hs] at h
  exact h.trans_eq (by ring)

end SpontaneousStochasticity.Defect
