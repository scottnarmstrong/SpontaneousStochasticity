module

public import SpontaneousStochasticity.Radial.Basic
public import SpontaneousStochasticity.Radial.BufferedCube
import SpontaneousStochasticity.Radial.HarmonicCorrection
import SpontaneousStochasticity.Radial.VolumeScale
import SpontaneousStochasticity.BlockDuality.OpenCube

/-! # The oscillation bound by harmonic replacement on the parent cube -/

public section

namespace SpontaneousStochasticity.Radial

open Homogenization Homogenization.Book.Ch03.ABK26 MeasureTheory FractionalNecas
open Algsuperdiff.Section4.Provider.ExcessDecay Algsuperdiff.Section4.Support
open scoped ENNReal Convolution

/-- The first oscillation bound of §5.2(ii) in centered coordinates. The
error of harmonic replacement includes the forced Laplace correction. -/
theorem exists_radial_oscillation_centered (d : ℕ) (hd : 2 ≤ d) (ζ : Vec d → ℝ)
    (hζ : Continuous ζ) (hcs : HasCompactSupport ζ) (hnn : ∀ x, 0 ≤ ζ x)
    (hrad : ∀ {a b}, euclideanNorm a = euclideanNorm b → ζ a = ζ b)
    (hzero : ∀ x, (1 / 2 : ℝ) ≤ euclideanNorm x → ζ x = 0) (hmass : ∫ x, ζ x = 1) :
    letI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (m : ℤ),
      let k := m + 3
      let Q := originCube d k
      let V := originCube d (m + 2)
      ∀ (a : Book.Ch02.CoeffOn (Book.Ch02.cubeDomain Q)) (ν σ : ℝ),
      0 < ν → 0 < σ →
      (∀ᵐ x ∂normalizedCubeMeasure Q, symmPart (a.toCoeffField x) = scalarMatrix ν) →
      ∀ (g : Vec d → Vec d),
      MemCubeEuclideanFullWsp Q ⟨3 / 8, by norm_num, by norm_num⟩ FiniteLpExponent.two g →
      ∀ w v : H1Function (openCubeSet Q),
      IsForcedEquation Q a w g → IsScalarForcedEquation Q σ v g → HasH10Difference Q w v →
      let L := ContinuousLinearMap.lsmul ℝ ℝ
      let w₀ := (openCubeSet Q).indicator w.toFun
      (ENNReal.ofReal ((3 : ℝ) ^ m))⁻¹ *
          eLpNorm (fun x => w.toFun x - (radialMollifier ζ m ⋆[L, volume] w₀) x) 2
            (normalizedCubeMeasure V) ≤
        C * radialComparisonBudget k a ν σ w g := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨A, hA, hbasic⟩ := exists_radial_basic_centered d hd
  obtain ⟨B, hB, hcorrection⟩ := exists_radial_harmonic_correction d
  let J := (ENNReal.ofReal ((3 : ℝ) ^ d)) ^ (1 / 2 : ℝ)
  have hJ : J < ∞ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  let C := (2 : ℝ≥0∞) * J * 27 * (A + B)
  have hC : C < ∞ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hJ) (by norm_num))
    (ENNReal.add_lt_top.mpr ⟨hA, hB⟩)
  refine ⟨C, hC, ?_⟩
  intro m k Q V a ν σ hν hσ hsym g hg w v hw hv htrace L w₀
  let h₀ : MemVectorL2 (openCubeSet Q) (0 : Vec d → Vec d) := MemLp.zero
  let h := forcedReplacement (Q := Q) (scalarComparator (d := d) (show (0 : ℝ) < 1 by norm_num)) w h₀
  have ⟨htraceH, hharm⟩ := radial_harmonic_replacement_spec Q w
  have hB₀ := hcorrection k hσ w v h g hg hv hharm htrace htraceH
  have hA₀ := hbasic k a ν σ hν hσ hsym g hg w v hw hv htrace
  let R := ENNReal.ofReal ((3 : ℝ) ^ k)
  have hl : (R⁻¹ * eLpNorm (fun x => w.toFun x - h.toFun x) 2 (normalizedCubeMeasure Q)) ≤
      (A + B) * radialComparisonBudget k a ν σ w g := by
    have hsplit : (fun x => w.toFun x - h.toFun x) =
        (fun x => w.toFun x - v.toFun x) + (fun x => v.toFun x - h.toFun x) := by
      funext x
      simp only [Pi.add_apply, sub_add_sub_cancel]
    rw [hsplit, add_mul]
    have hp := eLpNorm_add_le (μ := normalizedCubeMeasure Q)
      (f := fun x => w.toFun x - v.toFun x) (g := fun x => v.toFun x - h.toFun x)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    refine (mul_le_mul_right hp _).trans ?_
    rw [mul_add]
    refine add_le_add hA₀ (hB₀.trans ?_)
    have hb : (ENNReal.ofReal σ)⁻¹ * ENNReal.ofReal (Real.rpow 3 (3 / 8 * (k : ℝ))) *
        cubeEuclideanWspESeminorm Q ⟨3 / 8, by norm_num, by norm_num⟩ FiniteLpExponent.two g ≤
        radialComparisonBudget k a ν σ w g := by
      dsimp only [radialComparisonBudget]
      apply le_trans _ (le_add_left (le_refl (_ : ℝ≥0∞)))
      conv_lhs => rw [← one_mul (ENNReal.ofReal σ)⁻¹]
      gcongr
      exact le_add_right (le_refl _)
    simpa only [mul_assoc] using mul_le_mul_right hb B
  have hQ : openCube (0 : Vec d) ((3 : ℝ) ^ (m + 3)) = openCubeSet Q :=
    BlockDuality.block_openCube_origin k
  let wp := w.castDomain hQ.symm
  let hp := h.castDomain hQ.symm
  have hh : IsWeaklyHarmonicOn (openCube (0 : Vec d) ((3 : ℝ) ^ (m + 3))) hp := by
    unfold IsWeaklyHarmonicOn
    intro φ
    have htest := hharm (φ.castDomain hQ)
    rw [H10Function.castDomain_toH1Function_grad, ← congrArg volume.restrict hQ] at htest
    simpa only [hp, H1Function.grad_castDomain] using htest
  have hraw := radial_oscillation_le_harmonic_error 0 m ζ hζ hcs hnn hrad hzero hmass wp hp hh
  have hnorm := radial_one_level_normalized_l2 0 (m + 2)
    (fun x => wp.toFun x - (radialMollifier ζ m ⋆[L, volume]
      (openCube 0 ((3 : ℝ) ^ (m + 3))).indicator wp.toFun) x)
    (fun x => wp.toFun x - hp.toFun x) 2 (by simpa only [show m + 2 + 1 = m + 3 by omega] using hraw)
  simp only [show m + 2 + 1 = m + 3 by omega, wp, hp, H1Function.toFun_castDomain] at hnorm
  rw [hQ, ← radial_normalized_origin_eq, ← radial_normalized_origin_eq] at hnorm
  have hr : 0 < (3 : ℝ) ^ k := by positivity
  have hRcancel : R * R⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top
  let hinv := (ENNReal.ofReal ((3 : ℝ) ^ m))⁻¹
  have hscale : hinv * R = 27 := radial_cutoff_parent_scale m
  refine (mul_le_mul_right hnorm _).trans ?_
  calc
    _ = (2 * J * (hinv * R)) * (R⁻¹ *
          eLpNorm (fun x => w.toFun x - h.toFun x) 2 (normalizedCubeMeasure Q)) := by
          let N := eLpNorm (fun x => w.toFun x - h.toFun x) 2 (normalizedCubeMeasure Q)
          change hinv * (2 * J * N) = (2 * J * (hinv * R)) * (R⁻¹ * N)
          calc
            _ = (R * R⁻¹) * (hinv * (2 * J * N)) := by rw [hRcancel, one_mul]
            _ = _ := by ac_rfl
    _ ≤ _ := by
      rw [hscale, show C = 2 * J * 27 * (A + B) from rfl, mul_assoc (2 * J * 27)]
      exact mul_le_mul_right hl _

end SpontaneousStochasticity.Radial
