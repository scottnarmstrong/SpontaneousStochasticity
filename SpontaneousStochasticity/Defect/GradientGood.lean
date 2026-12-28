module

public import SpontaneousStochasticity.Defect.GradientSubcubes
public import SpontaneousStochasticity.CoarseObservables.Multiscale
import Homogenization.Besov.Poincare.Projection
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Finite.Properties

/-! # Gradient comparison on the common parent good event -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization Homogenization.Book
open Homogenization.Book.Ch05.Section53
open Algsuperdiff.Section3.Provider.Besov
open CoarseObservables (relativeCoarseEllipticity)

/-- All child-level gradient comparisons use the same parent ellipticity
event and the total depth of the two descendant partitions. -/
theorem finiteCutoff_scaled_gradient_partition_le {d : ℕ} [NeZero d] (a : RegCoeffField d)
    (ha : Ch04.AELocallyUniformlyEllipticField a) (Q W : TriadicCube d)
    (j k : ℕ) (hW : W ∈ descendantsAtDepth Q j) (s₀ : {v : ℝ // 0 < v}) (p q : Vec d) {M : ℝ} :
    let F := Ch04.triadicCoeffFamilyOfAELocallyUniformlyEllipticField a ha
    let ζ := fun R => Real.sqrt (s₀ : ℝ) • coarseScaleSeparation a ha R p q
    relativeCoarseEllipticity Q F (1 / 48) s₀ ≤ M →
    vecNormSq (ζ W - (fun i => descendantsAverage W k (fun R => ζ R i))) ≤
      2 * ((3 : ℝ) ^ (((j + k : ℕ) : ℝ) / 24) * M) *
        JUpperBoundWeakNorms.responseJPartitionDefectOnFamilyAtDepth F W k p q := by
  intro F ζ hgood
  let c := (s₀ : ℝ)
  let u := Real.sqrt c
  let g := fun R => coarseScaleSeparation a ha R p q
  let D := JUpperBoundWeakNorms.responseJPartitionDefectOnFamilyAtDepth F W k p q
  let m := Ch02.maxDescendantSigmaStarInvMatrixNormAtScale W (W.scale - (k : ℤ)) F
  have hc : 0 < c := s₀.2
  have hu : u ^ 2 = c := Real.sq_sqrt hc.le
  have hD : 0 ≤ D := WeakNormsMaximizer.responseJPartitionDefectOnFamilyAtDepth_nonneg F W k p q
  have he : ζ W - (fun i => descendantsAverage W k (fun R => ζ R i)) =
      u • (g W - (fun i => descendantsAverage W k (fun R => g R i))) := by
    funext i
    change u * (g W i) - descendantsAverage W k (fun R => u * g R i) =
      u * (g W i - descendantsAverage W k (fun R => g R i))
    dsimp only [descendantsAverage]
    rw [← Finset.mul_sum, mul_sub, mul_left_comm ((_:ℝ)⁻¹) u]
  have hmk : c * m ≤ (3 : ℝ) ^ (((j + k : ℕ) : ℝ) / 24) * M := by
    have hscale := scale_eq_sub_of_mem_descendantsAtDepth hW
    have hsub : W.scale - (k : ℤ) = Q.scale - ((j + k : ℕ) : ℤ) := by
      rw [Nat.cast_add]
      omega
    let U := descendantsAtScale W (W.scale - (k : ℤ))
    let T := descendantsAtScale Q (Q.scale - ((j + k : ℕ) : ℤ))
    have hU : U.Nonempty := descendantsAtScale_nonempty W (by omega)
    have hUT : ↑U ⊆ (↑T : Set (TriadicCube d)) := by
      have hU' : U = descendantsAtDepth W k := by
        dsimp only [U]
        rw [descendantsAtScale_eq_descendantsAtDepth W (by omega), show
          (W.scale - (W.scale - (k : ℤ))).toNat = k by omega]
      have hT' : T = descendantsAtDepth Q (j + k) := by
        dsimp only [T]
        rw [descendantsAtScale_eq_descendantsAtDepth Q (by omega), show
          (Q.scale - (Q.scale - ((j + k : ℕ) : ℤ))).toNat = j + k by omega]
      rw [hU', hT']
      exact fun _ hR => mem_descendantsAtDepth_add hW hR
    have hmax := Ch02.finsetSupReal_le_of_subset U T hU hUT (fun R => Ch02.coarseSigmaStarInvMatrixNorm R F)
    have hEll := maxDescendantSigmaStarInv_le_lambdaSqCoeffField_inv a ha Q (j + k)
      (s := 1 / 48) (by norm_num) (r := .finite 1) (by norm_num [Ch02.MultiscaleExponent.IsAdmissible])
    unfold Ch04.lambdaSqCoeffField at hEll
    rw [dite_eq_left ha, show 2 * (1 / 48 : ℝ) * ((j + k : ℕ) : ℝ) = ((j + k : ℕ) : ℝ) / 24 by ring] at hEll
    let L := (Ch02.lambdaSq Q (1 / 48) (.finite 1) F)⁻¹
    have hL : c * L ≤ M := (le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr hc.le)
      (Ch02.LambdaSq_finite_nonneg Q F (by norm_num) le_rfl))).trans hgood
    refine (mul_le_mul_of_nonneg_left (hmax.trans hEll) hc.le).trans ?_
    change c * ((3 : ℝ) ^ (((j + k : ℕ) : ℝ) / 24) * L) ≤ _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hL (by positivity)
  have hg := finiteCutoff_mean_gradient_subcubes a ha W k p q
  rw [he, vecNormSq_smul, hu]
  change c * _ ≤ _
  refine (mul_le_mul_of_nonneg_left hg hc.le).trans ?_
  change c * (2 * m * D) ≤ _
  rw [show c * (2 * m * D) = 2 * (c * m) * D by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmk (by norm_num)) hD

/-- The sum of three vector errors costs at most three times the sum of
their squared lengths. -/
theorem finiteCutoff_vecNormSq_three {d : ℕ} (x y z : Vec d) :
    vecNormSq (x + y + z) ≤ 3 * (vecNormSq x + vecNormSq y + vecNormSq z) := by
  simp only [vecNormSq, vecDot, Pi.add_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  nlinarith only [sq_nonneg (x i - y i), sq_nonneg (x i - z i), sq_nonneg (y i - z i)]

/-- The difference of two optimizer means is controlled by their energies. -/
theorem finiteCutoff_vecNormSq_sub {d : ℕ} (x y : Vec d) :
    vecNormSq (x - y) ≤ 2 * (vecNormSq x + vecNormSq y) := by
  simp only [vecNormSq, vecDot, Pi.sub_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  nlinarith only [sq_nonneg (x i + y i)]

end SpontaneousStochasticity.Defect
