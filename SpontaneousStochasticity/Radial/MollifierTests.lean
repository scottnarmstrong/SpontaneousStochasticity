module

public import SpontaneousStochasticity.FractionalNecas.TestRegularity
public import SpontaneousStochasticity.FractionalNecas.CubeDual

/-! # The uncentered and centered mollifier tests at each triadic scale -/

public section

namespace SpontaneousStochasticity.Radial

open Homogenization MeasureTheory FractionalNecas
open scoped ENNReal BigOperators

/-- The order-`1/8` positive norm of a globally smooth field is finite on the
unit cube. -/
private theorem radial_unit_test_finite {d : ℕ} (g : Vec d → Vec d)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) : necasUnitTestENorm necasOrder g < ∞ := by
  let G : CubeEuclideanWspSmoothTest (originCube d 0) necasOrder FiniteLpExponent.two := ⟨g, hg⟩
  unfold necasUnitTestENorm
  have hL := G.toCubeEuclideanWspField.normalizedEuclideanLpENorm_lt_top
  have hS := G.toCubeEuclideanWspField.eSeminorm_lt_top
  rw [CubeEuclideanWspSmoothTest.toCubeEuclideanWspField_toField,
    FiniteLpExponent.two_exponent] at hL
  rw [CubeEuclideanWspSmoothTest.toCubeEuclideanWspField_toField] at hS
  exact ENNReal.add_lt_top.mpr ⟨hL, hS⟩

/-- A fixed smooth field on the unit cube gives a smooth physical test by
inverse dilation. Its centered version uses the same fixed unit-frame mean,
and both positive norms cost precisely the inverse side length to order 1/8. -/
theorem radial_dilated_test_norms {d : ℕ} (G : Vec d → Vec d) (r : ℝ) (hr : 0 < r) :
    let c : Vec d := fun i => ∫ y, G y i ∂normalizedCubeMeasure (originCube d 0)
    let g : Vec d → Vec d := fun x => G (r⁻¹ • x)
    necasCubeTestENorm necasOrder 0 r g = (ENNReal.ofReal r) ^ (-(1 / 8 : ℝ)) *
        necasUnitTestENorm necasOrder G ∧
      necasCubeTestENorm necasOrder 0 r (fun x => g x - c) = (ENNReal.ofReal r) ^ (-(1 / 8 : ℝ)) *
        necasUnitTestENorm necasOrder (fun x => G x - c) ∧
      ((∀ i, Integrable (fun x => G x i) (normalizedCubeMeasure (originCube d 0))) →
        ∀ i, ∫ x, (g x - c) i ∂necasCubeMeasure 0 r = 0) := by
  let c : Vec d := fun i => ∫ y, G y i ∂normalizedCubeMeasure (originCube d 0)
  let g : Vec d → Vec d := fun x => G (r⁻¹ • x)
  have hcomp (x : Vec d) : g (necasCubeAffine 0 r x) = G x := by
    rw [necas_cube_affine_apply, add_zero]
    dsimp only [g]
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  refine ⟨?_, ?_, ?_⟩
  · unfold necasCubeTestENorm
    rw [show g ∘ necasCubeAffine 0 r = G from funext hcomp]
    rfl
  · unfold necasCubeTestENorm
    rw [show (fun x => g x - c) ∘ necasCubeAffine 0 r = fun x => G x - c from
      funext fun x => congrArg (· - c) (hcomp x)]
    rfl
  · intro hG i
    rw [← integral_necas_cube_affine 0 hr (fun x => (g x - c) i)]
    simp only [hcomp, Pi.sub_apply]
    rw [integral_sub (hG i) (integrable_const _), integral_const, measureReal_def,
      normalizedCubeMeasure_apply_univ, ENNReal.toReal_one, one_smul]
    exact sub_self _

/-- The finitely many normalized coordinate tests of a fixed smooth kernel,
and their centered versions, have a common positive finite bound. -/
theorem exists_radial_kernel_test_bound (d : ℕ) (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) :
    ∃ B : ℝ, 0 < B ∧ ∀ i : Fin d,
      let G : Vec d → Vec d := fun x => ((3 : ℝ) ^ d * ζ ((3 : ℝ) • x)) • basisVec i
      let c : Vec d := fun j => ∫ x, G x j ∂normalizedCubeMeasure (originCube d 0)
      necasUnitTestENorm necasOrder G ≤ ENNReal.ofReal B ∧
        necasUnitTestENorm necasOrder (fun x => G x - c) ≤ ENNReal.ofReal B := by
  classical
  let G (i : Fin d) : Vec d → Vec d := fun x => ((3 : ℝ) ^ d * ζ ((3 : ℝ) • x)) • basisVec i
  let c (i : Fin d) : Vec d := fun j => ∫ x, G i x j ∂normalizedCubeMeasure (originCube d 0)
  let K (i : Fin d) := necasUnitTestENorm necasOrder (G i) +
    necasUnitTestENorm necasOrder (fun x => G i x - c i)
  have hs (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (G i) := by
    have hscale : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec d => (3 : ℝ) • x) := by fun_prop
    exact (contDiff_const.mul (hζ.comp hscale)).smul contDiff_const
  have hK (i : Fin d) : K i < ∞ := ENNReal.add_lt_top.mpr
    ⟨radial_unit_test_finite _ (hs i), radial_unit_test_finite _ ((hs i).sub contDiff_const)⟩
  let T := ∑ i, K i
  have hT : T ≠ ∞ := ENNReal.sum_ne_top.mpr (fun i _ => (hK i).ne)
  refine ⟨T.toReal + 1, by positivity, ?_⟩
  intro i
  have hle : K i ≤ ENNReal.ofReal (T.toReal + 1) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hT,
      ENNReal.ofReal_one]
    exact (Finset.single_le_sum (f := K) (fun _ _ => zero_le) (Finset.mem_univ i)).trans
      (le_add_right (le_refl T))
  exact ⟨(le_add_right (le_refl _)).trans hle, (le_add_left (le_refl _)).trans hle⟩

end SpontaneousStochasticity.Radial
