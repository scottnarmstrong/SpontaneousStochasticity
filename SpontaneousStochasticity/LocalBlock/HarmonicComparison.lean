module

public import SpontaneousStochasticity.Radial.Negative
public import SpontaneousStochasticity.Radial.Laplace
import SpontaneousStochasticity.Radial.Basic
import SpontaneousStochasticity.Radial.HarmonicCorrection
import SpontaneousStochasticity.BlockDuality.OpenCube

/-! # Comparison with the same-trace harmonic replacement -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Homogenization.Book.Ch03.ABK26
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

/-- The order-3/8 load controls the passage from the forced Laplace
replacement to the harmonic replacement with the same trace. Combined
with radial comparison this gives a comparison budget. -/
theorem localBlock_compare_harmonicReplacement (d : ℕ) (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (k : ℤ)
      (a : Book.Ch02.CoeffOn (Book.Ch02.cubeDomain (originCube d k)))
      (ν σ : ℝ), 0 < ν → 0 < σ →
      let Q := originCube d k
      let μ := normalizedCubeMeasure Q
      (∀ᵐ x ∂μ, symmPart (a.toCoeffField x) = scalarMatrix ν) →
      ∀ (g : Vec d → Vec d) (w : H1Function (openCubeSet Q)),
        MemCubeEuclideanFullWsp Q ⟨3 / 8, by norm_num⟩ FiniteLpExponent.two g →
        IsForcedEquation Q a w g →
        let v := forcedReplacement (Q := Q)
          (scalarComparator (d := d) (show (0 : ℝ) < 1 by norm_num)) w
          (show MemVectorL2 (openCubeSet Q) (0 : Vec d → Vec d) from MemLp.zero)
        (ENNReal.ofReal ((3 : ℝ) ^ k))⁻¹ *
            eLpNorm (fun x => w.toFun x - v.toFun x) 2 μ ≤
          C * Radial.radialComparisonBudget k a ν σ w g := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨A, hA, hbasic⟩ := Radial.exists_radial_basic_centered d hd
  obtain ⟨B, hB, hcorr⟩ := Radial.exists_radial_harmonic_correction d
  refine ⟨A + B, ENNReal.add_lt_top.mpr ⟨hA, hB⟩, ?_⟩
  intro k a ν σ hν hσ Q μ hsym g w hg hw v
  have hgLp : MemLp (fun x => HilbertVec.ofVec (g x)) 2 μ := hg.1
  have hgRaw := (BlockDuality.block_memLp_normalized_origin_iff k g).1 hgLp
  rw [BlockDuality.block_openCube_origin] at hgRaw
  have hg₂ : MemVectorL2 (openCubeSet Q) g :=
    (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap.comp_memLp' hgRaw
  let wF := forcedReplacement (scalarComparator hσ) w hg₂.neg
  have hF : HasH10Difference Q w wF ∧ IsScalarForcedEquation Q σ wF g :=
    Radial.radial_forced_replacement_spec Q hσ w hg₂
  have hv : HasH10Difference Q w v ∧ IsWeaklyHarmonicOn (openCubeSet Q) v :=
    Radial.radial_harmonic_replacement_spec Q w
  have h₁ := hbasic k a ν σ hν hσ hsym g hg w wF hw hF.2 hF.1
  have h₂ := hcorr k hσ w wF v g hg hF.2 hv.2 hF.1 hv.1
  let L := (ENNReal.ofReal ((3 : ℝ) ^ k))⁻¹
  let R := Radial.radialComparisonBudget k a ν σ w g
  let E := ENNReal.ofReal
    (Book.Ch02.HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2)
      (rootPointwiseCoeffFamily Q a) (scalarMatrix σ))
  let D := (ENNReal.ofReal (ν / σ)) ^ (1 / 2 : ℝ) *
    eLpNorm (fun x => HilbertVec.ofVec (w.grad x)) 2 μ
  let G := (ENNReal.ofReal σ)⁻¹ * ENNReal.ofReal (Real.rpow 3 (3 / 8 * (k : ℝ))) *
    cubeEuclideanWspESeminorm Q ⟨3 / 8, by norm_num⟩ FiniteLpExponent.two g
  have hR : R = E * D + (1 + E ^ 2) * G := by
    change Radial.radialComparisonBudget k a ν σ w g = _
    dsimp only [Radial.radialComparisonBudget, E, D, G]
    change E * D + ((1 + E ^ 2) * (ENNReal.ofReal σ)⁻¹) *
      ENNReal.ofReal (Real.rpow 3 (3 / 8 * (k : ℝ))) *
      cubeEuclideanWspESeminorm Q ⟨3 / 8, by norm_num⟩ FiniteLpExponent.two g =
        E * D + (1 + E ^ 2) * G
    simp only [G, mul_assoc]
  have h₂' : L * eLpNorm (fun x => wF.toFun x - v.toFun x) 2 μ ≤ B * R := by
    calc
      _ ≤ B * G := h₂.trans_eq (by
        dsimp only [G, Q]
        ac_rfl)
      _ ≤ B * ((1 + E ^ 2) * G) := by
        apply mul_le_mul_right
        simpa only [one_mul] using mul_le_mul_left
          (le_add_right (le_rfl : (1 : ℝ≥0∞) ≤ 1) : 1 ≤ 1 + E ^ 2) G
      _ ≤ B * R := by
        rw [hR]
        exact mul_le_mul_right (le_add_left le_rfl) _
  let f₁ := fun x => w.toFun x - wF.toFun x
  let f₂ := fun x => wF.toFun x - v.toFun x
  have he : (fun x => w.toFun x - v.toFun x) = f₁ + f₂ := by
    funext x
    simp only [f₁, f₂, Pi.add_apply]
    ring
  rw [he]
  calc
    _ ≤ L * (eLpNorm f₁ 2 μ + eLpNorm f₂ 2 μ) :=
      mul_le_mul_right (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)) _
    _ ≤ _ := by rw [mul_add, add_mul]; exact add_le_add h₁ h₂'

end SpontaneousStochasticity.LocalBlock
