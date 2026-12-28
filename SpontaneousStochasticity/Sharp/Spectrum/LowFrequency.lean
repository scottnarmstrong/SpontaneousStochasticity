module

public import SpontaneousStochasticity.Sharp.Spectrum.GaussianFourier
public import SpontaneousStochasticity.Sharp.Spectrum.FrequencySplit
import Algsuperdiff.Section3.Provider.Stream.ShellBounds
import Algsuperdiff.Section3.Cutoff.CubeControlTransport

/-! # Finite-range dependence bounds small-frequency mass -/

public section

namespace SpontaneousStochasticity.Sharp.Spectrum

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Riesz TranslationSpectral Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section3.Provider.Stream
open scoped ENNReal NNReal

noncomputable section

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem gaussian_density_le_radius {r : ℝ} (hr : 0 < r)
    (s : ℝ≥0) (hs : (s : ℝ) = r⁻¹^2) (x : ℝ) :
    gaussianPDFReal 0 (2*s) x ≤ r := by
  unfold gaussianPDFReal
  have hroot : r⁻¹ ≤ Real.sqrt (2 * Real.pi * ((2*s : ℝ≥0) : ℝ)) := by
    rw [← Real.sqrt_sq (inv_nonneg.mpr hr.le)]
    apply Real.sqrt_le_sqrt
    rw [NNReal.coe_mul, NNReal.coe_ofNat, hs]
    nlinarith [mul_nonneg (show 0 ≤ Real.pi - 3 by linarith [Real.pi_gt_three])
      (sq_nonneg r⁻¹)]
  have he : Real.exp (-(x-0)^2 / (2 * ((2*s : ℝ≥0) : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  calc
    _ ≤ (Real.sqrt (2 * Real.pi * ((2*s : ℝ≥0) : ℝ)))⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ r := by
      rw [mul_one, ← inv_inv r]
      exact inv_anti₀ (inv_pos.mpr hr) hroot

private theorem heatLaw_cube_mass_le {r : ℝ} (hr : 0 < r)
    (s : ℝ≥0) (hs : (s : ℝ) = r⁻¹^2) (A : ℝ) (hA : 0 ≤ A) :
    (heatLaw d s).real (Metric.closedBall 0 A) ≤ (2*A*r)^d := by
  have hvar : (2*s : ℝ≥0) ≠ 0 := by
    intro hz
    have hz' := congrArg NNReal.toReal hz
    simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_zero, hs] at hz'
    exact (by positivity : 0 < 2 * r⁻¹^2).ne' hz'
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : ℝ) A)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.closedBall_eq_Icc, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hscalar : gaussianReal 0 (2*s) (Metric.closedBall 0 A) ≤ ENNReal.ofReal (2*A*r) := by
    rw [gaussianReal_apply_eq_integral 0 hvar]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ∫ _ in Metric.closedBall (0 : ℝ) A, r :=
        integral_mono (integrable_gaussianPDFReal _ _).restrict
          (integrable_const _) (gaussian_density_le_radius hr s hs)
      _ = _ := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.closedBall_eq_Icc, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith)]
        ring
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  rw [heatLaw, closedBall_pi 0 hA, Measure.pi_pi, ENNReal.ofReal_pow (by positivity)]
  simpa only [Pi.zero_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    Finset.prod_le_prod (s := (Finset.univ : Finset (Fin d))) (fun _ _ => hscalar)

/-- The squared L² norm of one matrix entry is bounded by the second moment
of the unit cube observable. -/
theorem norm_sq_column_le (hP : ShellLaw d γ cstar P) (a i : Fin d) :
    ‖rieszComplexCoordinate a (shellForcingL2 hP 0 (basisVec i) (basis_vecNorm_eq_one i))‖^2 ≤
      (24 : ℝ)^2 := by
  let F := rieszComplexCoordinate a (shellForcingL2 hP 0 (basisVec i) (basis_vecNorm_eq_one i))
  change ‖F‖^2 ≤ _
  rw [norm_sq_lp_integral]
  obtain ⟨hI, hB⟩ := observable_moment hP (n := 2) (by norm_num)
  have hz : (0 : Vec d) ∈ openCubeSet (originCube d 0) := by
    simp [mem_openCubeSet_originCube_iff]
  calc
    _ ≤ ∫ j, ShellField.j2Observable d (j 0)^2 ∂P.toMeasure := by
      apply integral_mono_ae
        ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).mp (Lp.memLp F)) hI
      filter_upwards [ae_column_coordinate hP a i] with j hj
      rw [hj, Complex.norm_real, Real.norm_eq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _) _ _
      exact (abs_entry_le_matrixOperatorNorm _ _ _).trans
        ((ShellField.matrixOperatorNorm_apply_le_unitCubeValueNorm (j 0) ⟨0,hz⟩).trans
          (Algsuperdiff.Section3.Cutoff.unitCubeValueNorm_le_j2Observable (j 0)))
    _ ≤ _ := by norm_num at hB ⊢; exact hB

/-- Finite-range dependence gives a uniform small-frequency mass estimate for
every entry of the shell. -/
theorem column_small_frequency_mass (hP : ShellLaw d γ cstar P)
    {r : ℝ} (hr : 0 < r) (a i : Fin d) :
    let F := rieszComplexCoordinate a (shellForcingL2 hP 0 (basisVec i) (basis_vecNorm_eq_one i))
    (shellSpectralMeasure hP F : Measure (EuclideanSpace ℝ (Fin d))).real {ξ | ‖ξ‖ ≤ r} ≤
      Real.exp 1 * (24 : ℝ)^2 * (2 * Real.sqrt d * r)^d := by
  intro F
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := shellSpectralMeasure hP F
  let s : ℝ≥0 := ⟨r⁻¹^2, sq_nonneg _⟩
  let B : Set (EuclideanSpace ℝ (Fin d)) := {ξ | ‖ξ‖ ≤ r}
  have hB : MeasurableSet B := measurableSet_le continuous_norm.measurable measurable_const
  have hcut : μ.real B ≤ Real.exp 1 * ∫ ξ, Real.exp (-(s : ℝ) * ‖ξ‖^2) ∂μ := by
    have hpt (ξ : EuclideanSpace ℝ (Fin d)) :
        B.indicator (fun _ => (1 : ℝ)) ξ ≤ Real.exp 1 * Real.exp (-(s : ℝ) * ‖ξ‖^2) := by
      by_cases h : ξ ∈ B
      · rw [Set.indicator_of_mem h, ← Real.exp_add, ← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        have hn : ‖ξ‖ ≤ r := h
        have hsq := pow_le_pow_left₀ (norm_nonneg ξ) hn 2
        have hh := mul_le_mul_of_nonneg_left hsq (sq_nonneg r⁻¹)
        have hrr : r⁻¹^2 * r^2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hr.ne', one_pow]
        rw [hrr] at hh
        rw [Real.exp_zero]
        change 0 ≤ 1 + -(r⁻¹^2) * ‖ξ‖^2
        linarith
      · rw [Set.indicator_of_notMem h]
        positivity
    have hi : Integrable (fun ξ => Real.exp (-(s : ℝ) * ‖ξ‖^2)) μ :=
      (integrable_const (1 : ℝ)).mono'
        (by fun_prop) (ae_of_all _ fun ξ => by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr s.2) (sq_nonneg _)))
    have hh := integral_mono ((integrable_const (1 : ℝ)).indicator hB) (hi.const_mul (Real.exp 1)) hpt
    rwa [integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one, integral_const_mul] at hh
  let S : Set (Vec d) := Metric.closedBall 0 (Real.sqrt d)
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hcov (x : Vec d) (hx : x ∉ S) : charFun μ (HilbertVec.ofVec x) = 0 := by
    change charFun (shellSpectralMeasure hP F : Measure _) (HilbertVec.ofVec x) = 0
    rw [charFun_real_observation hP F (fun j => j 0 0 a i) (ae_column_coordinate hP a i)]
    have hsep : Real.sqrt d < dist (0 : Vec d) x := by
      rw [dist_comm]
      exact lt_of_not_ge hx
    simp only [ShellField.translateSequence_apply,
      ShellField.translate_apply, zero_add]
    simp_rw [← Complex.ofReal_mul]
    rw [integral_complex_ofReal, integral_entry_mul_eq_zero hP hsep, Complex.ofReal_zero]
  have hmass : μ.real Set.univ ≤ (24 : ℝ)^2 := by
    change (shellSpectralMeasure hP F : Measure (EuclideanSpace ℝ (Fin d))).real Set.univ ≤ _
    rw [shellSpectralMeasure, unitaryCoefficientMeasure_real_univ]
    exact norm_sq_column_le hP a i
  have hf : Measurable (fun x : Vec d => charFun μ (HilbertVec.ofVec x)) :=
    measurable_charFun.comp (PiLp.continuous_toLp 2 _).measurable
  have hi : Integrable (fun x : Vec d => charFun μ (HilbertVec.ofVec x)) (heatLaw d s) :=
    (integrable_const ((24 : ℝ)^2)).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun x => (norm_charFun_le _).trans hmass)
  have hav : (∫ x, charFun μ (HilbertVec.ofVec x) ∂heatLaw d s).re ≤
      (24 : ℝ)^2 * (heatLaw d s).real S := by
    calc
      _ ≤ ‖∫ x, charFun μ (HilbertVec.ofVec x) ∂heatLaw d s‖ := Complex.re_le_norm _
      _ ≤ ∫ x, ‖charFun μ (HilbertVec.ofVec x)‖ ∂heatLaw d s := norm_integral_le_integral_norm _
      _ ≤ ∫ x, S.indicator (fun _ => (24 : ℝ)^2) x ∂heatLaw d s := by
        apply integral_mono hi.norm ((integrable_const _).indicator hS)
        intro x
        by_cases hx : x ∈ S
        · rw [Set.indicator_of_mem hx]
          exact (norm_charFun_le _).trans hmass
        · change ‖charFun μ (HilbertVec.ofVec x)‖ ≤ _
          rw [hcov x hx, norm_zero, Set.indicator_of_notMem hx]
      _ = _ := by rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_comm]
  change μ.real B ≤ _
  calc
    _ ≤ Real.exp 1 * ∫ ξ, Real.exp (-(s : ℝ) * ‖ξ‖^2) ∂μ := hcut
    _ ≤ Real.exp 1 * ((24 : ℝ)^2 * (heatLaw d s).real S) := by
      rw [integral_heat_cutoff]
      exact mul_le_mul_of_nonneg_left hav (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (heatLaw_cube_mass_le hr s rfl _ (Real.sqrt_nonneg _)) (sq_nonneg _)) (Real.exp_nonneg _)

/-- The non-degenerate potential projection forces a uniformly positive drift
variance for each coordinate. -/
theorem drift_variance_lower (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ v : ℝ, 0 < v ∧ ∀ (γ : ℝ) (P : ProbabilityMeasure (ShellSequence d))
      (hP : ShellLaw d γ cstar P) (i : Fin d),
        v ≤ ‖driftL2 hP (by omega : 1 ≤ d) i‖^2 := by
  let E := cstar * Real.log 3
  have hE : 0 < E := mul_pos hcstar (Real.log_pos (by norm_num))
  let C := 2 * (d : ℝ)^3 * Real.exp 1 * (24 : ℝ)^2 * (2 * Real.sqrt d)^d
  have hC : 0 < C := by dsimp [C]; positivity
  let r := min 1 (E / (2*C))
  have hr : 0 < r := lt_min (by norm_num) (div_pos hE (by positivity))
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrC : r ≤ E / (2*C) := min_le_right _ _
  have hrd : r^d ≤ r := by
    simpa only [pow_one] using pow_le_pow_of_le_one hr.le hr1 (show 1 ≤ d by omega)
  let v := E / (4 * (d : ℝ) * r⁻¹^2)
  have hv : 0 < v := by dsimp [v]; positivity
  refine ⟨v, hv, ?_⟩
  intro γ P hP i
  have he := projected_energy_le hP (by omega : 1 ≤ d) hr i
  have hl (b : Fin d) := column_small_frequency_mass hP hr b i
  dsimp only at he hl
  have hsum : (∑ b : Fin d, (shellSpectralMeasure hP
      (rieszComplexCoordinate b (shellForcingL2 hP 0 (basisVec i) (basis_vecNorm_eq_one i))) :
          Measure (EuclideanSpace ℝ (Fin d))).real {ξ | ‖ξ‖ ≤ r}) ≤
      (d : ℝ) * (Real.exp 1 * (24 : ℝ)^2 * (2 * Real.sqrt d * r)^d) := by
    calc
      _ ≤ ∑ _ : Fin d, Real.exp 1 * (24 : ℝ)^2 * (2 * Real.sqrt d * r)^d :=
        Finset.sum_le_sum fun b _ => hl b
      _ = _ := by simp
  have hh := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2 * (d : ℝ)^2 by positivity)
  have hsmall : 2 * (d : ℝ)^2 * ((d : ℝ) *
      (Real.exp 1 * (24 : ℝ)^2 * (2 * Real.sqrt d * r)^d)) ≤ E / 2 := by
    rw [mul_pow]
    calc
      _ = C * r^d := by dsimp [C]; ring
      _ ≤ C * r := mul_le_mul_of_nonneg_left hrd hC.le
      _ ≤ C * (E / (2*C)) := mul_le_mul_of_nonneg_left hrC hC.le
      _ = _ := by field_simp
  have hcoef : 0 < 4 * (d : ℝ) * r⁻¹^2 := by positivity
  change v ≤ _
  dsimp only [v]
  apply (div_le_iff₀ hcoef).mpr
  change E ≤ _ at he
  linarith

end
end SpontaneousStochasticity.Sharp.Spectrum
