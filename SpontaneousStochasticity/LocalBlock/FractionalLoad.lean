module

public import SpontaneousStochasticity.Pairing.Basic
public import Homogenization.Book.Ch03.ABK26.LocalCoarseGrainingDefinitions
import SpontaneousStochasticity.Holderlocal.FractionalLoad
import SpontaneousStochasticity.Holderlocal.LoadNorm
import SpontaneousStochasticity.FractionalCaccioppoli.LoadTranslation
import SpontaneousStochasticity.Radial.FractionalPoincare
import SpontaneousStochasticity.Classical.CubeGeometry
import Algsuperdiff.Section4.Provider.Regularity.FractionalPoincare

/-! # The fractional load on a good cell -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization Homogenization.Book.Ch03.ABK26
open Algsuperdiff.Section4 Support Provider.Regularity
open scoped ENNReal

private noncomputable abbrev eighthThree : FractionalOrder :=
  ⟨3 / 8, by constructor <;> norm_num⟩

private noncomputable abbrev halfOrder : FractionalOrder :=
  ⟨1 / 2, by constructor <;> norm_num⟩

private theorem localBlock_kernel_three_eighths_eq {d : ℕ} (F : Vec d → Vec d)
    (p : Vec d × Vec d) :
    cubeEuclideanWspKernel eighthThree FiniteLpExponent.two F p =
      (euclideanDist p.1 p.2 ^ (1 / 8 : ℝ)) •
        cubeEuclideanWspKernel halfOrder FiniteLpExponent.two F p := by
  by_cases hp : p.1 = p.2
  · simp only [cubeEuclideanWspKernel_apply, hp, sub_self,
      show HilbertVec.ofVec (0 : Vec d) = 0 from rfl, smul_zero]
  have ht : 0 < euclideanDist p.1 p.2 := by
    rw [euclideanDist_eq_norm_sub_ofVec]
    apply norm_pos_iff.mpr
    intro hn
    exact hp ((HilbertVec.continuousLinearEquivVec d).symm.injective (sub_eq_zero.mp hn))
  simp only [cubeEuclideanWspKernel_apply, smul_smul, FiniteLpExponent.two_exponent,
    ENNReal.toReal_ofNat]
  change euclideanDist p.1 p.2 ^ (-(3 / 8 + (d : ℝ) / 2)) • _ =
    (euclideanDist p.1 p.2 ^ (1 / 8 : ℝ) *
      euclideanDist p.1 p.2 ^ (-(1 / 2 + (d : ℝ) / 2))) • _
  rw [← Real.rpow_add ht]
  congr 2
  ring

private theorem localBlock_euclideanDist_le_cube_side {d : ℕ} {R : ℝ} (hR : 0 < R)
    {z x y : Vec d} (hx : x ∈ openCube z R) (hy : y ∈ openCube z R) :
    euclideanDist x y ≤ (d : ℝ) * R := by
  rw [Classical.openCube_eq_supBall z hR, Metric.mem_ball] at hx hy
  rw [euclideanDist, euclideanNorm_eq_norm_ofVec]
  apply (HilbertVec.norm_ofVec_le_mul_norm _).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← dist_eq_norm]
  linarith only [dist_triangle_right x y z, hx, hy]

private theorem localBlock_kernel_three_eighths_bound {d : ℕ} {R : ℝ} (hR : 0 < R)
    (z : Vec d) (F : Vec d → Vec d)
    (hhalf : MemLp (cubeEuclideanWspKernel halfOrder FiniteLpExponent.two F) 2
      (normalizedGagliardoMeasureOn (openCube z R))) :
    let μ := normalizedGagliardoMeasureOn (openCube z R)
    let G := ENNReal.ofReal (((d : ℝ) * R) ^ (1 / 8 : ℝ))
    let J := cubeEuclideanWspKernel eighthThree FiniteLpExponent.two F
    MemLp J 2 μ ∧ eLpNorm J 2 μ ≤
      G * eLpNorm (cubeEuclideanWspKernel halfOrder FiniteLpExponent.two F) 2 μ := by
  intro μ G J
  let U := openCube z R
  let H := cubeEuclideanWspKernel halfOrder FiniteLpExponent.two F
  have hU : MeasurableSet U := by
    rw [show U = Metric.ball z (R / 2) from Classical.openCube_eq_supBall z hR]
    exact measurableSet_ball
  have hv : volume U = ENNReal.ofReal (R ^ d) := Classical.volume_openCube_side z hR
  have hvp : 0 < volume U := by rw [hv]; exact ENNReal.ofReal_pos.mpr (pow_pos hR d)
  have hvt : volume U ≠ ⊤ := by rw [hv]; exact ENNReal.ofReal_ne_top
  let : IsProbabilityMeasure (normalizedVolumeMeasureOn U) :=
    isProbabilityMeasure_normalizedVolumeMeasureOn hvp hvt
  have haeU : ∀ᵐ x ∂normalizedVolumeMeasureOn U, x ∈ U := by
    rw [normalizedVolumeMeasureOn_def]
    exact Measure.ae_smul_measure (ae_restrict_mem hU) _
  have hae : ∀ᵐ p ∂μ, p.1 ∈ U ∧ p.2 ∈ U := by
    rw [show μ = normalizedGagliardoMeasureOn U from rfl,
      normalizedGagliardoMeasureOn_eq_smul_prod hvp hvt]
    exact Measure.ae_smul_measure
      ((Measure.ae_prod_iff_ae_ae (hU.prod hU)).2 (by
        filter_upwards [haeU] with x hx
        filter_upwards [haeU] with y hy
        exact ⟨hx, hy⟩)) _
  have ht : Measurable (fun p : Vec d × Vec d => euclideanDist p.1 p.2 ^ (1 / 8 : ℝ)) := by
    simp only [euclideanDist_eq_norm_sub_ofVec]
    have h : Measurable (HilbertVec.ofVec : Vec d → HilbertVec d) :=
      (PiLp.continuous_toLp 2 _).measurable
    exact ((h.comp measurable_fst).sub (h.comp measurable_snd)).norm.pow_const _
  have hm : AEStronglyMeasurable J μ := by
    have he : J = fun p => (euclideanDist p.1 p.2 ^ (1 / 8 : ℝ)) • H p :=
      funext (localBlock_kernel_three_eighths_eq F)
    rw [he]
    exact ht.aestronglyMeasurable.smul hhalf.aestronglyMeasurable
  let a := ((d : ℝ) * R) ^ (1 / 8 : ℝ)
  have ha : 0 ≤ a := Real.rpow_nonneg (by positivity) _
  have hnorm : ∀ᵐ p ∂μ, ‖J p‖ ≤ ‖(a • H) p‖ := by
    filter_upwards [hae] with p hp
    change ‖cubeEuclideanWspKernel eighthThree FiniteLpExponent.two F p‖ ≤ _
    rw [localBlock_kernel_three_eighths_eq F, Pi.smul_apply, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
      abs_of_nonneg (Real.rpow_nonneg (euclideanDist_nonneg _ _) _)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (euclideanDist_nonneg _ _)
        (localBlock_euclideanDist_le_cube_side hR hp.1 hp.2) (by norm_num)) (norm_nonneg _)
  have hb := eLpNorm_mono_ae (p := 2) hm hnorm
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg ha] at hb
  exact ⟨(hhalf.const_smul a).mono hm hnorm, hb⟩

/-- The Hölder estimate on a parent-window load controls its order-3/8
fractional seminorm, then fractional Poincaré controls the centered L² term.
The normalized estimate is uniform in the window and in the Hölder exponent in
its range. -/
theorem localBlock_centeredFractionalLoad (d : ℕ) [NeZero d] :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (j : ℤ) (z : Vec d) (β : ℝ), 0 < β → β ≤ 1 / 4 →
      ∀ F : Vec d → Vec d,
        let r := (3 : ℝ) ^ j
        let U := openCube z r
        let Q := originCube d j
        let μ := normalizedCubeMeasure Q
        let g := fun x => F (x + z)
        let K := Pairing.pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ F)
        let s : FractionalOrder := ⟨3 / 8, by constructor <;> norm_num⟩
        ContinuousOn F (closure U) → K < ⊤ →
        MemCubeEuclideanFullWsp Q s FiniteLpExponent.two g ∧
          eLpNorm (fun x => HilbertVec.ofVec (g x) -
            ∫ y, HilbertVec.ofVec (g y) ∂μ) 2 μ +
            ENNReal.ofReal (r ^ (3 / 8 : ℝ)) * cubeEuclideanWspESeminorm Q s FiniteLpExponent.two g ≤
              C * (ENNReal.ofReal (r ^ (1 - β)) * K) := by
  obtain ⟨A, hA, hhalf⟩ := Holderlocal.holderlocal_fractional_load d
  obtain ⟨_, _, hfull⟩ := Holderlocal.holderlocal_centered_load d
  let D := (cubeEuclideanWspMetricComparisonConstant d FiniteLpExponent.two) ^ (1 / 2 : ℝ)
  let B := ENNReal.ofReal (3 * A * (d : ℝ) ^ (1 / 8 : ℝ))
  have hD : D < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (cubeEuclideanWspMetricComparisonConstant_lt_top d FiniteLpExponent.two).ne
  refine ⟨(D + 1) * B, ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨hD, by norm_num⟩)
    ENNReal.ofReal_lt_top, ?_⟩
  intro j z β hβ hβ₁ F r U Q μ g K s hF hK
  let m := j - 2
  have hm : m + 2 = j := sub_add_cancel j 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hF' : ContinuousOn F (closure (openCube z ((3 : ℝ) ^ (m + 2)))) := by rwa [hm]
  have hK' : Pairing.pairingHolderSeminormOn
      (openCube z ((3 : ℝ) ^ (m + 2))) (1 - β) (HilbertVec.ofVec ∘ F) < ⊤ := by rwa [hm]
  obtain ⟨hMemHalf, hHalf⟩ := hhalf m z β hβ hβ₁ F hF' hK'
  have hg := (hfull m z β hβ hβ₁ F hF' hK').1
  rw [hm] at hMemHalf hHalf hg
  obtain ⟨hMemThree, hThree⟩ := localBlock_kernel_three_eighths_bound hr z F hMemHalf
  have hvol : volume U = ENNReal.ofReal (r ^ d) := Classical.volume_openCube_side z hr
  have hNormG : normalizedGagliardoMeasureOn U =
      (ENNReal.ofReal (volume U).toReal⁻¹ • volume.restrict U).prod (volume.restrict U) := by
    rw [normalizedGagliardoMeasureOn_def, normalizedVolumeMeasureOn_def, hvol,
      ENNReal.toReal_ofReal (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
  have he := FractionalCaccioppoli.caccLoad_openCube_translate z j s FiniteLpExponent.two F
  dsimp only at he
  rw [← hNormG] at he
  have hs : MemCubeEuclideanWsp Q s FiniteLpExponent.two g := he.2.1.mpr hMemThree
  let E := ENNReal.ofReal (r ^ (3 / 8 : ℝ)) * cubeEuclideanWspESeminorm Q s FiniteLpExponent.two g
  let H := eLpNorm (cubeEuclideanWspKernel halfOrder FiniteLpExponent.two F) 2
    (normalizedGagliardoMeasureOn U)
  have hRscale : r ^ (1 / 2 : ℝ) = 3 * (3 : ℝ) ^ ((m : ℝ) / 2) := by
    rw [show r = (3 : ℝ) ^ j from rfl, ← Real.rpow_intCast_mul (by norm_num : (0 : ℝ) ≤ 3)]
    have hexp : (j : ℝ) * (1 / 2) = 1 + (m : ℝ) / 2 := by
      dsimp [m]
      push_cast
      ring
    rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one]
  have hRnorm : (3 : ℝ) ^ ((1 - β) * (m : ℝ)) ≤ r ^ (1 - β) := by
    rw [show r = (3 : ℝ) ^ j from rfl, ← Real.rpow_intCast_mul (by norm_num : (0 : ℝ) ≤ 3),
      mul_comm (1 - β)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply mul_le_mul_of_nonneg_right _ (by linarith only [hβ₁])
    exact Int.cast_le.mpr (by dsimp [m]; omega)
  have hRprod : r ^ (3 / 8 : ℝ) * ((d : ℝ) * r) ^ (1 / 8 : ℝ) =
      (d : ℝ) ^ (1 / 8 : ℝ) * (3 * (3 : ℝ) ^ ((m : ℝ) / 2)) := by
    rw [Real.mul_rpow (by positivity : 0 ≤ (d : ℝ)) hr.le,
      mul_comm ((d : ℝ) ^ _), ← mul_assoc, ← Real.rpow_add hr, mul_comm, ← hRscale]
    congr 2
    norm_num
  have hsmall : E ≤ B * (ENNReal.ofReal (r ^ (1 - β)) * K) := by
    unfold E
    rw [he.2.2]
    calc
      _ ≤ ENNReal.ofReal (r ^ (3 / 8 : ℝ)) *
          (ENNReal.ofReal (((d : ℝ) * r) ^ (1 / 8 : ℝ)) * H) :=
        mul_le_mul_right hThree _
      _ = ENNReal.ofReal ((d : ℝ) ^ (1 / 8 : ℝ) * 3) *
          (ENNReal.ofReal ((3 : ℝ) ^ ((m : ℝ) / 2)) * H) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hRprod, ← mul_assoc,
          ENNReal.ofReal_mul (by positivity), mul_assoc]
      _ ≤ ENNReal.ofReal ((d : ℝ) ^ (1 / 8 : ℝ) * 3) *
          (ENNReal.ofReal (A * r ^ (1 - β)) * K) := by
        exact mul_le_mul_right (hHalf.trans (mul_le_mul_left
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hRnorm hA.le)) _)) _
      _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
          show (d : ℝ) ^ (1 / 8 : ℝ) * 3 * A = 3 * A * (d : ℝ) ^ (1 / 8 : ℝ) by ring,
          ENNReal.ofReal_mul (by positivity), mul_assoc]
  have hc := Radial.radial_fractional_poincare_centered j s hg
  change _ ≤ D * ENNReal.ofReal (r ^ (3 / 8 : ℝ)) *
    cubeEuclideanWspESeminorm Q s FiniteLpExponent.two g at hc
  rw [mul_assoc] at hc
  refine ⟨⟨by simpa only [FiniteLpExponent.two_exponent] using hg, hs⟩, ?_⟩
  calc
    _ ≤ D * E + E := add_le_add_left hc _
    _ = (D + 1) * E := by rw [add_mul, one_mul]
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_right hsmall _

end SpontaneousStochasticity.LocalBlock
