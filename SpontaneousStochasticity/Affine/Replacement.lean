module

public import SpontaneousStochasticity.Affine.Approximation
public import Algsuperdiff.Section4.Support.AffineExcess
import SpontaneousStochasticity.Affine.InnerEnergy
import SpontaneousStochasticity.Tiling.Index
import Algsuperdiff.Section3.Provider.ErrorComparison.CubeMonotonicity
import Algsuperdiff.Section4.Provider.ExcessDecay.EdFinalInputs
import Algsuperdiff.Section4.Provider.ExcessDecay.StabilityIndexCube
import Homogenization.PDE.HarmonicCube
import Homogenization.CoarseGraining.ThetaEllipticity

/-!
# The inner-cube harmonic replacement error

Restrict the original solution to the central child, take its Laplace
replacement there, and use the exact one-level amplification of the defect.
-/

public section

namespace SpontaneousStochasticity.Affine

open Homogenization Homogenization.Book MeasureTheory
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay

variable {d : ℕ}

private theorem replacement_child_mem (d : ℕ) (j : ℤ) :
    originCube d (j - 1) ∈ descendantsAtDepth (originCube d j) 1 :=
  Algsuperdiff.Section3.Provider.ErrorComparison.originCube_mem_descendantsAtDepth d j 1

/-- The order-one-thirty-second defect increases by at most
`3^(1/32)` from the centered cube to its central child. -/
theorem affine_central_child_defect_le [NeZero d] (j : ℤ) (a : Ch03.CoeffFamily d)
    (s₀ : ℝ) :
    Ch02.HomogenizationErrorOnCube (originCube d (j - 1)) (1 / 32) .infinity (.finite 2) a
        (scalarMatrix s₀) ≤
      Real.rpow 3 (1 / 32 : ℝ) *
        Ch02.HomogenizationErrorOnCube (originCube d j) (1 / 32) .infinity (.finite 2) a
          (scalarMatrix s₀) := by
  have hh := mem_descendantsAtScale_sub_nat_of_mem_descendantsAtDepth (replacement_child_mem d j)
  have he := homogenizationErrorOnCube_infinity_two_descendant_index_le a (scalarMatrix s₀)
    (by norm_num : (0 : ℝ) < 1 / 32) le_rfl hh
  simpa only [sub_sub_cancel, Int.toNat_one, Nat.cast_one, mul_one] using he

/-- At every positive reference value, the normalized error of the harmonic replacement on
the first smaller centered cube is bounded by the top defect times the
top excess plus the magnitude of the top affine slope. -/
theorem exists_triadic_replacement_error (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℤ) (a : Ch03.CoeffFamily d) (nu s₀ : ℝ), 0 < nu → 0 < s₀ →
      let Q := originCube d j
      let R := originCube d (j - 1)
      let η := Ch02.HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) a (scalarMatrix s₀)
      η ≤ 1 → ∀ (u : Ch03.CubeSolution Q a),
        (∀ᵐ x ∂volumeMeasureOn (openCubeSet Q),
          symmPart ((a.coeffOn Q).toCoeffField x) = nu • (1 : Mat d)) →
        ∀ {lam Lam : ℝ}, IsEllipticFieldOn lam Lam (openCubeSet Q) (a.coeffOn Q).toCoeffField →
        ∀ c g, IsAffineMinimizer (openCubeSet Q) u.toH1.toFun c g →
          ∃ (v : H1Function (Ch02.cubeDomain R)) (w : H10Function (Ch02.cubeDomain R)),
            IsWeaklyHarmonicOn (Ch02.cubeDomain R : Set (Vec d)) v ∧
            (∀ x, v.toFun x = u.toH1.toFun x - w.toH1Function.toFun x) ∧
            (∀ x, v.grad x = u.toH1.grad x - w.toH1Function.grad x) ∧
            ((3 : ℝ) ^ (-j)) * cubeLpNorm R 2 (fun x => u.toH1.toFun x - v.toFun x) ≤
              C * η * (affineExcessScaled j (openCubeSet Q) u.toH1.toFun + slopeMagnitude g) := by
  obtain ⟨A, hA, happ⟩ := exists_triadic_harmonic_approximation d
  obtain ⟨B, hB, henergy⟩ := exists_triadic_affine_inner_energy d
  let K := Real.rpow 3 (1 / 32 : ℝ)
  have hK : 0 < K := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨A * K * Real.sqrt B, by positivity, ?_⟩
  intro j a nu s₀ hnu hs₀
  dsimp only
  intro hη u hs lam Lam ha c g hmin
  let Q := originCube d j
  let R := originCube d (j - 1)
  let η := Ch02.HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) a (scalarMatrix s₀)
  let ηR := Ch02.HomogenizationErrorOnCube R (1 / 32) .infinity (.finite 2) a (scalarMatrix s₀)
  let S := affineExcessScaled j (openCubeSet Q) u.toH1.toFun + slopeMagnitude g
  let U := (Ch02.cubeDomain R : Set (Vec d))
  have hR := replacement_child_mem d j
  have hsub := openCubeSet_subset_of_mem_descendantsAtDepth hR
  let uR := u.restrictToOpenSubcube ha hR
  have haq : (a.coeffOn R).toCoeffField =ᵐ[volumeMeasureOn U] (a.coeffOn Q).toCoeffField :=
    a.restrictsTo_of_subset hsub
  have hhar := uR.isHarmonic.of_ae_eq_coeff haq.symm
  have hu : Ch03.IsForcedEquation R a uR.toH1 0 := by
    intro w
    simpa only [Pi.zero_apply, vecDot_zero_left, integral_zero] using hhar.2 w
  have hsR : ∀ᵐ x ∂volumeMeasureOn (openCubeSet R),
      symmPart ((a.coeffOn R).toCoeffField x) = nu • (1 : Mat d) := by
    filter_upwards [haq, hs.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))] with x hx hy
    rw [hx, hy]
  obtain ⟨v, w, hv, hvalue, hgrad⟩ := exists_harmonicReplacementPair
    (Ch02.cubeDomain R).isDomain (Ch02.cubeDomain R).nonempty uR.toH1
  have hvConst : Ch03.IsConstantCoeffForcedEquation R (scalarComparator (d := d) hs₀) v 0 := by
    intro φ
    simpa only [scalarComparator_matrix, matVecMul_scalarMatrix, vecDot_smul_left,
      integral_const_mul, Pi.zero_apply, vecDot_zero_left, integral_zero, mul_zero] using
      congrArg (s₀ * ·) (hv φ)
  have htrace : HasZeroTraceDifferenceOn U uR.toH1 v :=
    ⟨w, fun x => (eq_sub_iff_add_eq.mp (hvalue x)).symm,
      fun x => (eq_sub_iff_add_eq.mp (hgrad x)).symm⟩
  have happR := happ (j - 1) a nu s₀ hnu hs₀ uR.toH1 v hu hvConst htrace hsR
  have hgradR : uR.toH1.grad = u.toH1.grad := AHarmonicFunction.grad_restrictToOpenSubcube u ha hR
  have hvalR : uR.toH1.toFun = u.toH1.toFun := rfl
  rw [hvalR, hgradR] at happR
  have henergyQ := henergy j a nu s₀ hnu hs₀ hη u hs c g hmin
  have hS : 0 ≤ S := add_nonneg
    (mul_nonneg (zpow_pos (by norm_num) _).le (affineExcessRaw_nonneg _ _))
    (slopeMagnitude_nonneg _)
  have hroot :
      Real.sqrt (nu / s₀) * Real.sqrt (cubeAverage R (fun x => vecNormSq (u.toH1.grad x))) ≤
        Real.sqrt B * S := by
    rw [← Real.sqrt_mul (div_nonneg hnu.le hs₀.le)]
    exact (Real.sqrt_le_sqrt henergyQ).trans_eq (by rw [Real.sqrt_mul hB.le, Real.sqrt_sq hS])
  have hηR : 0 ≤ ηR := by
    have hh := (Tiling.tiling_index_weights R a ⟨s₀, hs₀⟩
      (by norm_num : (0 : ℝ) < 1 / 32)).2.2
    rw [show (2 : ℝ) * (1 / 32) = 1 / 16 by norm_num] at hh
    exact (Ch02.HomogenizationErrorOnCube_infinity_one_nonneg R a (scalarMatrix s₀)
      (by norm_num : (0 : ℝ) < 1 / 16)).trans hh
  have hηcomp : ηR ≤ K * η := affine_central_child_defect_le j a s₀
  have hscale : (3 : ℝ) ^ (-j) ≤ ((3 : ℝ) ^ (j - 1))⁻¹ := by
    rw [← zpow_neg]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  refine ⟨v, w, hv, hvalue, hgrad, ?_⟩
  calc
    _ ≤ ((3 : ℝ) ^ (j - 1))⁻¹ * cubeLpNorm R 2 (fun x => u.toH1.toFun x - v.toFun x) :=
      mul_le_mul_of_nonneg_right hscale ENNReal.toReal_nonneg
    _ ≤ (A * ηR) * (Real.sqrt (nu / s₀) * Real.sqrt (cubeAverage R (fun x => vecNormSq (u.toH1.grad x)))) := by
      simpa only [← mul_assoc, ηR, R] using happR
    _ ≤ (A * ηR) * (Real.sqrt B * S) := mul_le_mul_of_nonneg_left hroot (mul_nonneg hA.le hηR)
    _ ≤ (A * (K * η)) * (Real.sqrt B * S) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hηcomp hA.le)
        (mul_nonneg (Real.sqrt_nonneg _) hS)
    _ = _ := by ring

end SpontaneousStochasticity.Affine
