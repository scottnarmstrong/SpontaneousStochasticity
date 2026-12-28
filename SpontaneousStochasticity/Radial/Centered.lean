module

public import SpontaneousStochasticity.Radial.Oscillation
public import SpontaneousStochasticity.Radial.OscillationMean
public import SpontaneousStochasticity.Radial.FluxReadout

/-! # The radial comparison on the centered triadic lattice -/

public section

namespace SpontaneousStochasticity.Radial

open Homogenization Homogenization.Book.Ch03.ABK26 MeasureTheory
open scoped ENNReal Convolution

/-- The potential estimate and both radial consequences with a single
finite constant for all centered cubes and admissible loads. -/
theorem exists_radial_comparison_centered (d : ℕ) (hd : 2 ≤ d) (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hcs : HasCompactSupport ζ) (hnn : ∀ x, 0 ≤ ζ x)
    (hrad : ∀ {a b}, euclideanNorm a = euclideanNorm b → ζ a = ζ b)
    (hzero : ∀ x, (1 / 2 : ℝ) ≤ euclideanNorm x → ζ x = 0) (hmass : ∫ x, ζ x = 1) :
    letI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (m k : ℤ),
      let Q := originCube d k
      ∀ (a : Book.Ch02.CoeffOn (Book.Ch02.cubeDomain Q)) (ν σ : ℝ), 0 < ν → 0 < σ →
      (∀ᵐ x ∂normalizedCubeMeasure Q, symmPart (a.toCoeffField x) = scalarMatrix ν) →
      ∀ (g : Vec d → Vec d),
      MemCubeEuclideanFullWsp Q ⟨3 / 8, by norm_num, by norm_num⟩ FiniteLpExponent.two g →
      ∀ w v : H1Function (openCubeSet Q),
      IsForcedEquation Q a w g → IsScalarForcedEquation Q σ v g → HasH10Difference Q w v →
      let b := radialComparisonBudget k a ν σ w g
      (ENNReal.ofReal ((3 : ℝ) ^ k))⁻¹ *
          eLpNorm (fun x => w.toFun x - v.toFun x) 2 (normalizedCubeMeasure Q) ≤ C * b ∧
      (k = m + 1 → (ENNReal.ofReal σ)⁻¹ * ‖HilbertVec.ofVec (fun i => ∫ x in openCubeSet Q,
        radialMollifier ζ m (-x) * matVecMul (a.toCoeffField x - scalarMatrix σ) (w.grad x) i)‖ₑ ≤ C * b) ∧
      (k = m + 3 →
        let V := originCube d (m + 2)
        let M := radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (openCubeSet Q).indicator w.toFun
        (ENNReal.ofReal ((3 : ℝ) ^ m))⁻¹ *
          eLpNorm (fun x => w.toFun x - M x) 2 (normalizedCubeMeasure V) ≤ C * b ∧
        (ENNReal.ofReal ((3 : ℝ) ^ m))⁻¹ *
          eLpNorm (fun x => w.toFun x - volumeAverage (openCubeSet V) w.toFun) 2 (normalizedCubeMeasure V) ≤
            C * (eLpNorm (fun x => HilbertVec.ofVec (fun i => (fderiv ℝ M x) (basisVec i))) 2
              (normalizedCubeMeasure V) + b)) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨A, hA, hbasic⟩ := exists_radial_basic_centered d hd
  obtain ⟨B, hB, hflux⟩ := exists_radial_flux_centered d hd ζ hζ hrad
  obtain ⟨D, hD, hosc⟩ := exists_radial_oscillation_centered d hd ζ hζ.continuous hcs hnn hrad hzero hmass
  obtain ⟨P, hP, hmean⟩ := exists_radial_oscillation_mean d
  let C := A + B + 2 * D + 9 * P
  have hC : C < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨hA, hB⟩, ENNReal.mul_lt_top (by norm_num) hD⟩,
    ENNReal.mul_lt_top (by norm_num) hP⟩
  have hC₀ : A + B ≤ C := (le_add_right (le_refl _)).trans (le_add_right (le_refl _))
  have hCA : A ≤ C := (le_add_right (le_refl _)).trans hC₀
  have hCB : B ≤ C := (le_add_left (le_refl _)).trans hC₀
  have hCD : 2 * D ≤ C := (le_add_left (le_refl _)).trans (le_add_right (le_refl _))
  have hCP : 9 * P ≤ C := le_add_left (le_refl _)
  have hCD₁ : D ≤ C := by
    refine le_trans ?_ hCD
    rw [two_mul]
    exact le_add_right (le_refl _)
  refine ⟨C, hC, ?_⟩
  intro m k Q a ν σ hν hσ hsym g hg w v hw hv htr b
  refine ⟨(hbasic k a ν σ hν hσ hsym g hg w v hw hv htr).trans (mul_le_mul_left hCA b), ?_, ?_⟩
  · intro hk
    subst k
    exact (hflux m a ν σ hν hσ hsym g hg w v hw hv htr).trans (mul_le_mul_left hCB b)
  · intro hk V M
    subst k
    have ho := hosc m a ν σ hν hσ hsym g hg w v hw hv htr
    constructor
    · exact ho.trans (mul_le_mul_left hCD₁ b)
    · have hV : openCubeSet V ⊆ openCubeSet Q := by
        intro x hx
        rw [mem_openCubeSet_originCube_iff] at hx ⊢
        have hr : (0 : ℝ) < (3 : ℝ) ^ (m + 2) := by positivity
        have hs : (3 : ℝ) ^ (m + 3) = 3 * (3 : ℝ) ^ (m + 2) := by
          rw [show m + 3 = m + 2 + 1 by omega, zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0), mul_comm]
        intro i
        rw [hs]
        exact ⟨by linarith only [(hx i).1, hr], by linarith only [(hx i).2, hr]⟩
      let wV := w.restrict (isOpen_openCubeSet V) hV
      have hM : ContDiff ℝ 1 M := (radial_mollification_contDiff m (measurableSet_openCubeSet Q) w ζ hζ hcs).of_le
        (by simp)
      let u := H1Function.ofContDiffOnIsOpenBoundedConvexDomain (isOpenBoundedConvexDomain_openCubeSet V) hM
      have hmeanV := hmean (m + 2) wV u
      change eLpNorm (fun x => w.toFun x - volumeAverage (openCubeSet V) w.toFun) 2 (normalizedCubeMeasure V) ≤
        2 * eLpNorm (fun x => w.toFun x - M x) 2 (normalizedCubeMeasure V) +
          P * ENNReal.ofReal ((3 : ℝ) ^ (m + 2)) *
            eLpNorm (fun x => HilbertVec.ofVec (fun i => (fderiv ℝ M x) (basisVec i))) 2
              (normalizedCubeMeasure V) at hmeanV
      have h9 : (ENNReal.ofReal ((3 : ℝ) ^ m))⁻¹ * ENNReal.ofReal ((3 : ℝ) ^ (m + 2)) = 9 := by
        have hm : 0 < (3 : ℝ) ^ m := by positivity
        rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), ENNReal.ofReal_mul hm.le, ← mul_assoc,
          ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hm) ENNReal.ofReal_ne_top, one_mul]
        norm_num
      refine (mul_le_mul_right hmeanV _).trans ?_
      let N := eLpNorm (fun x => HilbertVec.ofVec (fun i => (fderiv ℝ M x) (basisVec i))) 2
        (normalizedCubeMeasure V)
      have hscale : (ENNReal.ofReal ((3 : ℝ) ^ m))⁻¹ * (P * ENNReal.ofReal ((3 : ℝ) ^ (m + 2)) * N) =
          9 * P * N := by
        calc
          _ = ((ENNReal.ofReal ((3 : ℝ) ^ m))⁻¹ * ENNReal.ofReal ((3 : ℝ) ^ (m + 2))) * P * N := by ac_rfl
          _ = _ := by rw [h9]
      rw [mul_add, mul_left_comm _ 2, hscale, mul_add, add_comm]
      exact add_le_add (mul_le_mul_left hCP _) ((mul_le_mul_right ho 2).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_left hCD b))

end SpontaneousStochasticity.Radial
