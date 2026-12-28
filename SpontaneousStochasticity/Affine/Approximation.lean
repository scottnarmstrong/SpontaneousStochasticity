module

public import SpontaneousStochasticity.Affine.PhysicalDual
public import Algsuperdiff.Section4.Support.Dirichlet
public import Homogenization.Book.Ch02.HomogenizationError
import SpontaneousStochasticity.FractionalNecas.Estimate
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport
import SpontaneousStochasticity.Affine.Energy
import Algsuperdiff.Section4.Provider.ExcessDecay.AffineSplitHarmonic
import SpontaneousStochasticity.Tiling.Index
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges.Energy
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges.H1Casts
import Homogenization.CoarseGraining.ResponseIdentities.Foundations.Algebra
import Homogenization.CoarseGraining.ThetaEllipticity

/-!
# Harmonic approximation on centered triadic cubes

Combine the homogeneous half-exponent estimate with fractional Nečas
and the index comparison to read out the normalized potential error.
-/

public section

namespace SpontaneousStochasticity.Affine

open Homogenization Homogenization.Book MeasureTheory
open Algsuperdiff.Section4.Provider.ExcessDecay Algsuperdiff.Section4.Support
open SpontaneousStochasticity.FractionalNecas
open scoped ENNReal

variable {d : ℕ}

private theorem triadic_energy_eq_viscosity (n : ℤ) (a : Ch03.CoeffFamily d) (nu : ℝ)
    (u : H1Function (Ch02.cubeDomain (originCube d n) : Set (Vec d)))
    (hs : ∀ᵐ x ∂volumeMeasureOn (openCubeSet (originCube d n)),
      symmPart ((a.coeffOn (originCube d n)).toCoeffField x) = nu • (1 : Mat d)) :
    let Q := originCube d n
    cubeAverage Q (coefficientEnergyDensity (Ch03.publicCoeffField Q a) u.grad) =
      nu * cubeAverage Q (fun x => vecNormSq (u.grad x)) := by
  dsimp only
  let Q := originCube d n
  rw [Ch03.cubeAverage_coefficientEnergyDensity_publicCoeffField_eq_localizedCoeffEnergyValue,
    Ch03.localizedCoeffEnergyValue_eq_volumeAverage_coefficientEnergyDensity]
  have henergy :
      coefficientEnergyDensity (a.coeffOn Q).toCoeffField u.grad
        =ᵐ[volumeMeasureOn (openCubeSet Q)] fun x => nu * vecNormSq (u.grad x) := by
    filter_upwards [hs] with x hx
    rw [coefficientEnergyDensity, hx, matVecMul_smul_one, vecDot_smul_right, vecNormSq]
  rw [Ch03.volumeAverage_eq_of_ae_eq henergy]
  change volumeAverage (openCubeSet Q) (nu • (fun x => vecNormSq (u.grad x))) = _
  rw [volumeAverage_smul]
  congr 1
  simp only [volumeAverage, cubeAverage, volume_openCubeSet_eq_volume_cubeSet,
    volume_cubeSet_toReal, setIntegral_cubeSet_eq_setIntegral_openCubeSet, Q]

/-- On centered triadic cubes at any positive reference value, the normalized L² error of the
harmonic replacement has the factor `η_Q √(ν/s₀)`. -/
theorem exists_triadic_harmonic_approximation (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℤ) (a : Ch03.CoeffFamily d) (nu s₀ : ℝ), 0 < nu → ∀ hs₀ : 0 < s₀,
      let Q := originCube d n
      let U := (Ch02.cubeDomain Q : Set (Vec d))
      ∀ (u v : H1Function U),
        Ch03.IsForcedEquation Q a u 0 →
        Ch03.IsConstantCoeffForcedEquation Q (scalarComparator (d := d) hs₀) v 0 →
        HasZeroTraceDifferenceOn U u v →
        (∀ᵐ x ∂volumeMeasureOn (openCubeSet Q),
          symmPart ((a.coeffOn Q).toCoeffField x) = nu • (1 : Mat d)) →
        ((3 : ℝ) ^ n)⁻¹ * cubeLpNorm Q 2 (fun x => u.toFun x - v.toFun x) ≤
          C * Ch02.HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) a (scalarMatrix s₀) *
            Real.sqrt (nu / s₀) * Real.sqrt (cubeAverage Q (fun x => vecNormSq (u.grad x))) := by
  obtain ⟨Ccmp, hCcmp, hcmp⟩ := exists_triadic_homogeneous_fractional_endpoint d
  obtain ⟨Cnec, _, hCnec, hnec⟩ := exists_necas_openCube_inv_mul_l2_le_gradient_dual d
  let C := (Cnec * Ccmp).toReal
  refine ⟨1 + C, by positivity, ?_⟩
  intro n a nu s₀ hnu hs₀
  dsimp only
  intro u v hu hv htrace hsymm
  let Q := originCube d n
  let U := (Ch02.cubeDomain Q : Set (Vec d))
  let r : ℝ := (3 : ℝ) ^ n
  have hr : 0 < r := zpow_pos (by norm_num) _
  have hQ : U = openCube (0 : Vec d) r := by
    change (Ch02.cubeDomain Q : Set (Vec d)) = _
    rw [Ch02.cubeDomain_coe, ZeroTraceNegativeNorm.openCube_eq_translateSet_originCube,
      translateSet_zero]
  have hmeasure : necasCubeMeasure (0 : Vec d) r = normalizedCubeMeasure Q := by
    rw [necas_cube_measure_eq_restrict 0 hr, ← hQ, normalizedCubeMeasure, cubeMeasure,
      cubeVolume_eq_scaleFactor_pow, show U = openCubeSet Q from Ch02.cubeDomain_coe Q,
      volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    rfl
  obtain ⟨w, hw, hwg⟩ := htrace
  have hwfun : w.toH1Function.toFun = fun x => u.toFun x - v.toFun x := by
    funext x
    rw [hw x, add_sub_cancel_left]
  have hwgrad : w.toH1Function.grad = fun x => u.grad x - v.grad x := by
    funext x
    rw [hwg x, add_sub_cancel_left]
  let datum : Ch03.CoarseGrainingComparisonDatum Q a
      (scalarComparator (d := d) hs₀) 0 :=
    ⟨u, v, hu, hv, ⟨w, Filter.EventuallyEq.of_eq hwfun⟩⟩
  have h := hcmp n a s₀ hs₀ datum
  change ENNReal.ofReal s₀ * ( (ENNReal.ofReal r) ^ (-(1 / 8 : ℝ)) * necasCubeMeanFreeDualENorm
    necasOrder 0 r (fun x => u.grad x - v.grad x)) ≤ Ccmp * ENNReal.ofReal _ at h
  let w₀ : H10Function (openCube (0 : Vec d) r) := Ch03.castH10Domain hQ w
  have hw₀fun : w₀.toH1Function.toFun = w.toH1Function.toFun :=
    Ch03.castH10Domain_toH1Function_toFun hQ w
  have hw₀grad : w₀.toH1Function.grad = w.toH1Function.grad :=
    Ch03.castH10Domain_toH1Function_grad hQ w
  have hread := hnec 0 r hr w₀
  rw [hmeasure, hw₀fun, hwfun, hw₀grad, hwgrad] at hread
  have hread' := mul_le_mul_right hread (ENNReal.ofReal s₀)
  rw [mul_left_comm (ENNReal.ofReal s₀) Cnec] at hread'
  have hcore := hread'.trans (mul_le_mul_right h Cnec)
  rw [← mul_assoc Cnec, triadic_energy_eq_viscosity n a nu u hsymm, Real.sqrt_mul hnu.le] at hcore
  have hindex := (Tiling.tiling_index_weights Q a ⟨s₀, hs₀⟩
    (by norm_num : (0 : ℝ) < 1 / 32)).2.2
  rw [show (2 : ℝ) * (1 / 32) = 1 / 16 by norm_num] at hindex
  let η := Ch02.HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) a (scalarMatrix s₀)
  let H := Real.sqrt (cubeAverage Q (fun x => vecNormSq (u.grad x)))
  have hη : 0 ≤ η :=
    (Ch02.HomogenizationErrorOnCube_infinity_one_nonneg Q a (scalarMatrix s₀)
      (by norm_num : (0 : ℝ) < 1 / 16)).trans hindex
  have hgrad_nonneg : 0 ≤ Real.sqrt nu * H :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hbound := mul_le_mul_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hindex (Real.sqrt_nonneg s₀)) hgrad_nonneg)) (Cnec * Ccmp)
  have hfinal := hcore.trans hbound
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hCnec.ne hCcmp.ne) ENNReal.ofReal_ne_top) hfinal
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hs₀.le, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hr.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (Real.sqrt_nonneg s₀) hη) hgrad_nonneg)] at hreal
  have hfactor : Real.sqrt s₀ * Real.sqrt nu = s₀ * Real.sqrt (nu / s₀) := by
    rw [Real.sqrt_div hnu.le]
    field_simp [(Real.sqrt_pos.2 hs₀).ne']
    exact Real.sq_sqrt hs₀.le
  have hcancel : r⁻¹ * cubeLpNorm Q 2 (fun x => u.toFun x - v.toFun x) ≤
      C * (η * (Real.sqrt (nu / s₀) * H)) := by
    apply (mul_le_mul_iff_right₀ hs₀).mp
    refine hreal.trans_eq ?_
    change C * (Real.sqrt s₀ * η * (Real.sqrt nu * H)) = _
    calc
      _ = C * η * H * (Real.sqrt s₀ * Real.sqrt nu) := by ring
      _ = _ := by rw [hfactor]; ring
  calc
    _ ≤ C * (η * (Real.sqrt (nu / s₀) * H)) := hcancel
    _ ≤ (1 + C) *
        (Ch02.HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) a (scalarMatrix s₀) *
          (Real.sqrt (nu / s₀) * Real.sqrt (cubeAverage Q (fun x => vecNormSq (u.grad x))))) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (mul_nonneg hη (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    _ = _ := by ring

/-- On centered triadic cubes at any positive reference value, the affine Dirichlet corrector has
the factor `|e| η_Q (1 + η_Q)`. -/
theorem exists_triadic_affine_corrector_decay (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℤ) (a : Ch03.CoeffFamily d) (nu s₀ : ℝ), 0 < nu → 0 < s₀ →
      let Q := originCube d n
      let U := (Ch02.cubeDomain Q : Set (Vec d))
      ∀ (u : Ch03.CubeSolution Q a) (l : H1Function U) (e : Vec d),
        (∀ x, l.grad x = e) →
        HasZeroTraceDifferenceOn U u.toH1 l →
        (∀ᵐ x ∂volumeMeasureOn (openCubeSet Q),
          symmPart ((a.coeffOn Q).toCoeffField x) = nu • (1 : Mat d)) →
        ∀ {lam Lam : ℝ}, IsEllipticFieldOn lam Lam U (a.coeffOn Q).toCoeffField →
        let η := Ch02.HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) a (scalarMatrix s₀)
        ((3 : ℝ) ^ n)⁻¹ * cubeLpNorm Q 2 (fun x => u.toH1.toFun x - l.toFun x) ≤
          C * Real.sqrt (vecNormSq e) * η * (1 + η) := by
  obtain ⟨C, hC, happ⟩ := exists_triadic_harmonic_approximation d
  refine ⟨2 * C, by positivity, ?_⟩
  intro n a nu s₀ hnu hs₀
  dsimp only
  intro u l e hl ht hs lam Lam ha
  let Q := originCube d n
  let η := Ch02.HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) a (scalarMatrix s₀)
  have hu : Ch03.IsForcedEquation Q a u.toH1 0 := by
    intro w
    simpa only [Pi.zero_apply, vecDot_zero_left, integral_zero] using u.isHarmonic.2 w
  have hv : Ch03.IsConstantCoeffForcedEquation Q (scalarComparator (d := d) hs₀) l 0 := by
    have hlH := isWeaklyHarmonicOn_of_grad_const (u := l) (A := e) hl
    intro w
    simpa only [scalarComparator_matrix, matVecMul_scalarMatrix, vecDot_smul_left,
      integral_const_mul, Pi.zero_apply, vecDot_zero_left, integral_zero, mul_zero] using
      congrArg (s₀ * ·) (hlH w)
  have h := happ n a nu s₀ hnu hs₀ u.toH1 l hu hv ht hs
  obtain ⟨w, _, hw⟩ := ht
  have hgrad (x : Vec d) : u.toH1.grad x = e + w.toH1Function.grad x := by rw [hw x, hl x]
  have henergy := (affine_dirichlet_energy_le_bCoarse (Ch02.cubeDomain Q)
    (a.coeffOn Q) u ha e w hgrad).trans (affine_bCoarse_le_defect Q a hs₀ e)
  have henergy_eq := triadic_energy_eq_viscosity n a nu u.toH1 hs
  dsimp only at henergy_eq
  rw [Ch03.cubeAverage_coefficientEnergyDensity_publicCoeffField_eq_localizedCoeffEnergyValue]
    at henergy_eq
  change Ch02.variationEnergyValue (Ch02.cubeDomain Q) (a.coeffOn Q) u = _ at henergy_eq
  rw [henergy_eq] at henergy
  have henergy' : (nu / s₀) * cubeAverage Q (fun x => vecNormSq (u.toH1.grad x)) ≤
      vecNormSq e * (1 + 2 * η ^ 2 + Real.sqrt 2 * η) := by
    calc
      _ = (nu * cubeAverage Q (fun x => vecNormSq (u.toH1.grad x))) / s₀ := by ring
      _ ≤ (s₀ * vecNormSq e * (1 + 2 * η ^ 2 + Real.sqrt 2 * η)) / s₀ :=
        div_le_div_of_nonneg_right henergy hs₀.le
      _ = _ := by field_simp
  have hindex := (Tiling.tiling_index_weights Q a ⟨s₀, hs₀⟩
    (by norm_num : (0 : ℝ) < 1 / 32)).2.2
  rw [show (2 : ℝ) * (1 / 32) = 1 / 16 by norm_num] at hindex
  have hη : 0 ≤ η := (Ch02.HomogenizationErrorOnCube_infinity_one_nonneg Q a (scalarMatrix s₀)
    (by norm_num : (0 : ℝ) < 1 / 16)).trans hindex
  have hsqrt₂ : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  have hpoly : 1 + 2 * η ^ 2 + Real.sqrt 2 * η ≤ (2 * (1 + η)) ^ 2 := by
    nlinarith only [hη, sq_nonneg η, mul_le_mul_of_nonneg_right hsqrt₂ hη]
  have hroot :
      Real.sqrt (nu / s₀) * Real.sqrt (cubeAverage Q (fun x => vecNormSq (u.toH1.grad x))) ≤
        Real.sqrt (vecNormSq e) * (2 * (1 + η)) := by
    rw [← Real.sqrt_mul (div_nonneg hnu.le hs₀.le)]
    refine (Real.sqrt_le_sqrt (henergy'.trans
      (mul_le_mul_of_nonneg_left hpoly (vecNormSq_nonneg e)))).trans_eq ?_
    rw [Real.sqrt_mul (vecNormSq_nonneg e), Real.sqrt_sq (by positivity)]
  calc
    _ ≤ (C * η) * (Real.sqrt (nu / s₀) * Real.sqrt (cubeAverage Q (fun x => vecNormSq (u.toH1.grad x)))) := by
      simpa only [← mul_assoc, η, Q] using h
    _ ≤ (C * η) * (Real.sqrt (vecNormSq e) * (2 * (1 + η))) :=
      mul_le_mul_of_nonneg_left hroot (mul_nonneg hC.le hη)
    _ = _ := by ring

end SpontaneousStochasticity.Affine
