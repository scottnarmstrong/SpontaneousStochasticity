module

public import SpontaneousStochasticity.CoarseObservables.Multiscale
public import SpontaneousStochasticity.Composite.CutoffDefectMoments
public import Algsuperdiff.Section3.Cutoff.Symmetry
public import Algsuperdiff.Section3.Cutoff.CoefficientFamily
public import Algsuperdiff.Section3.Observable.CutoffMultiscaleEllipticity
import SpontaneousStochasticity.Tiling.IndexComparison
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Relative coarse ellipticity at the cutoff scale -/

public section

namespace SpontaneousStochasticity.Composite

open Algsuperdiff.Section3 Homogenization Homogenization.Book MeasureTheory
open SpontaneousStochasticity.CoarseObservables
open scoped ENNReal

/-- On the cutoff carrier the two measurable ellipticity observables give
the corresponding relative coarse ellipticity of the genuine field. -/
theorem cutoff_relativeEllipticity_eq {d : ℕ} [NeZero d] (M : ABKModel d)
    (n m : ℤ) {s : ℝ} (hs : 0 < s) (a : {v : ℝ // 0 < v}) (ω : Cutoff.CutoffSample d) :
    let q : CoarseEllipticityExponent := .finite ⟨1, le_rfl⟩
    relativeCoarseEllipticity (originCube d n) (Cutoff.coefficientCutoffTriadicCoeffFamily M m ω) s a =
      a.1⁻¹ * Observable.cutoffUpperEllipticity M n m s hs q ω +
        a.1 * Observable.cutoffLowerEllipticityInv M n m s hs q ω := by
  intro q
  rw [Observable.cutoffUpperEllipticity_eq_literal, Observable.cutoffLowerEllipticityInv_eq_literal]
  unfold relativeCoarseEllipticity Observable.cutoffUpperEllipticityLiteral
    Observable.cutoffLowerEllipticityInvLiteral Ch04.LambdaSqCoeffField Ch04.lambdaSqCoeffField
  simp only [dite_eq_left (Cutoff.coefficientCutoff_aeLocallyUniformlyEllipticField M m ω)]
  rfl

/-- The order-p bound for relative ellipticity on a translated tile at
the cutoff scale. Either orientation is read by the corresponding
preserving transformation of the cutoff sample. -/
theorem cutoff_relativeEllipticity_moments (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ 8 * γ₀ ≤ 1 / 512 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (m : ℤ) (ν : {v : ℝ // 0 < v}) (z : Vec d) (adjoint : Bool) (p : ℝ), 1 ≤ p →
          let M := cutoffABKModel P hP ν
          let T := Cutoff.translateCutoffSample z ∘
            (if adjoint then Cutoff.negateCutoffSample else id)
          eLpNorm (fun ω => relativeCoarseEllipticity (originCube d m)
            (Cutoff.coefficientCutoffTriadicCoeffFamily M m (T ω)) (1 / 64)
            (effectiveDiffusivity P hP m ν)) (ENNReal.ofReal p) (Cutoff.cutoffSampleLaw M).toMeasure ≤
              ENNReal.ofReal (C * p ^ 4) := by
  obtain ⟨c, C, g, hc, hC, hg, hg₁, hdef⟩ := cutoff_own_scale_defect_moments d cstar hcstar
  refine ⟨4 + 12 * C, g, by positivity, hg, hg₁, ?_⟩
  intro γ hγ hγg P hP m ν z adjoint p hp M T
  let : NeZero d := ⟨by have := M.shellPrefix.dimension; omega⟩
  let S := effectiveDiffusivity P hP m ν
  let μ := (Cutoff.cutoffSampleLaw M).toMeasure
  let Q := originCube d m
  let a := Cutoff.coefficientCutoffTriadicCoeffFamily M m
  let Z := fun ω => relativeCoarseEllipticity Q (a ω) (1 / 64) S
  let X := Observable.cutoffHomogenizationError M m ⟨1 / 128, by norm_num⟩
  have hm : Measurable Z := by
    let q : CoarseEllipticityExponent := .finite ⟨1, le_rfl⟩
    have H := cutoff_relativeEllipticity_eq M m m (by norm_num : (0 : ℝ) < 1 / 64) S
    simp_rw [Z, Q, a, H]
    exact (measurable_const.mul (Observable.measurable_cutoffUpperEllipticity M m m _ _ q)).add
      (measurable_const.mul (Observable.measurable_cutoffLowerEllipticityInv M m m _ _ q))
  have hz : MeasurePreserving (Cutoff.translateCutoffSample z) μ μ :=
    ⟨Cutoff.measurable_translateCutoffSample z, Cutoff.map_translateCutoffSample_cutoffSampleLaw M z⟩
  have ht : MeasurePreserving T μ μ := by
    cases adjoint
    · exact hz.comp (MeasurePreserving.id μ)
    · exact hz.comp ⟨Cutoff.measurable_negateCutoffSample, Cutoff.map_negateCutoffSample_cutoffSampleLaw M⟩
  have hx : X =ᵐ[μ] fun ω => Ch02.HomogenizationErrorOnCube Q (1 / 128) .infinity (.finite 2)
      (a ω) (scalarMatrix S.1) := by
    rw [show scalarMatrix (S : ℝ) = Observable.isotropicComparatorMatrix
        (Annealed.sigmaBar M m) by
      change scalarMatrix (effectiveDiffusivity P hP m ν : ℝ) = _
      rw [effectiveDiffusivity_eq_sigmaBar P hP m ν]
      rfl]
    exact Observable.cutoffHomogenizationError_ae_eq_homogenizationErrorOnCube M m ⟨1 / 128, by norm_num⟩
  have hz₀ (ω : Cutoff.CutoffSample d) : 0 ≤ Z ω := by
    rw [show Z ω = _ from cutoff_relativeEllipticity_eq M m m (by norm_num) S ω]
    exact add_nonneg
      (mul_nonneg (inv_nonneg.mpr S.2.le) (Observable.cutoffUpperEllipticity_nonneg M m m _ _ _ ω))
      (mul_nonneg S.2.le (Observable.cutoffLowerEllipticityInv_nonneg M m m _ _ _ ω))
  have hZe : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ 4 + 6 * X ω ^ 2 := by
    filter_upwards [hx] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (hz₀ ω), hω]
    have h := Tiling.tiling_index_comparison Q (a ω) S (u := 1 / 128) (by norm_num)
    norm_num only [show (2 : ℝ) * (1 / 128) = 1 / 64 by norm_num] at h
    exact h
  have hp₁ : 1 ≤ ENNReal.ofReal p := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hp₀ : ENNReal.ofReal p ≠ 0 := (zero_lt_one.trans_le hp₁).ne'
  have hγ₁ : γ ≤ 1 := by
    have hh := (mul_le_mul_of_nonneg_left hγg (by norm_num : (0 : ℝ) ≤ 8)).trans hg₁
    linarith only [hh]
  have hexp : Real.exp (-c / γ) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hγ.le)
  have hp₄ : p ≤ p ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hp (by norm_num : (1 : ℕ) ≤ 4)
  have hp₄₀ : 0 ≤ p ^ 4 := by positivity
  have hX : eLpNorm (fun ω => (X ω) ^ 2) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (2 * C * p ^ 4) := by
    have h := hdef γ hγ hγg P hP m ν (1 / 128) p (by norm_num) (by norm_num) hp
    apply h.trans (ENNReal.ofReal_le_ofReal _)
    have hleft := (mul_le_of_le_one_right (zero_le_one.trans hp) hγ₁).trans hp₄
    have hright := mul_le_of_le_one_right hp₄₀ hexp
    calc
      _ ≤ C * (p ^ 4 + p ^ 4) := mul_le_mul_of_nonneg_left (add_le_add hleft hright) hC.le
      _ = _ := by ring
  change eLpNorm (Z ∘ T) (ENNReal.ofReal p) μ ≤ _
  rw [eLpNorm_comp_measurePreserving hm.aestronglyMeasurable ht]
  let F : Cutoff.CutoffSample d → ℝ := fun ω => (X ω) ^ 2
  let K : Cutoff.CutoffSample d → ℝ := fun _ => 4
  have hK : eLpNorm K (ENNReal.ofReal p) μ = ENNReal.ofReal 4 := by
    rw [eLpNorm_const 4 hp₀ (IsProbabilityMeasure.ne_zero μ), measure_univ,
      ENNReal.one_rpow, mul_one, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  have hF : eLpNorm ((6 : ℝ) • F) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (12 * C * p ^ 4) := by
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    rw [show 12 * C * p ^ 4 = 6 * (2 * C * p ^ 4) by ring, ENNReal.ofReal_mul (by norm_num)]
    exact mul_le_mul_right hX _
  calc
    _ ≤ eLpNorm (K + (6 : ℝ) • F) (ENNReal.ofReal p) μ :=
      eLpNorm_mono_ae_real hm.aestronglyMeasurable hZe
    _ ≤ ENNReal.ofReal (4 + 12 * C * p ^ 4) :=
      (eLpNorm_add_le hp₁).trans ((add_le_add hK.le hF).trans_eq
        (ENNReal.ofReal_add (by norm_num) (by positivity)).symm)
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      rw [add_mul]
      exact add_le_add_left (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hp)) _)

end SpontaneousStochasticity.Composite
