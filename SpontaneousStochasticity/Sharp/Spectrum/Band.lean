module

public import SpontaneousStochasticity.Sharp.Spectrum.LowFrequency
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # A uniformly non-degenerate bounded band of directional frequencies -/

public section

namespace SpontaneousStochasticity.Sharp.Spectrum

open MeasureTheory ProbabilityTheory Homogenization TranslationSpectral
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal InnerProductSpace

noncomputable section

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The real part of a characteristic function is the integrated cosine. -/
theorem charFun_re_eq_integral_cos (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] (x : EuclideanSpace ℝ (Fin d)) :
    (charFun μ x).re = ∫ ξ, Real.cos (inner ℝ ξ x) ∂μ := by
  rw [charFun_apply]
  have hi : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      Complex.exp ((inner ℝ ξ x : ℂ) * Complex.I)) μ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (ae_of_all _ fun ξ => by rw [Complex.norm_exp_ofReal_mul_I])
  have hh := (integral_re (𝕜 := ℂ) hi).symm
  change (∫ ξ, Complex.exp ((inner ℝ ξ x : ℂ) * Complex.I) ∂μ).re =
    ∫ ξ, (Complex.exp ((inner ℝ ξ x : ℂ) * Complex.I)).re ∂μ at hh
  refine hh.trans ?_
  apply integral_congr_ae
  exact ae_of_all _ fun ξ => by simp [Complex.exp_mul_I, ← Complex.ofReal_cos]

/-- At the separation twice the dependence range, the directional cosine
has vanishing spectral integral. -/
theorem drift_cosine_zero (hP : ShellLaw d γ cstar P) (hd : 1 ≤ d) (i : Fin d) :
    let μ : Measure (EuclideanSpace ℝ (Fin d)) := shellSpectralMeasure hP (driftL2 hP hd i)
    (∫ ξ, Real.cos (2 * Real.sqrt d * ξ i) ∂μ) = 0 := by
  intro μ
  let z : EuclideanSpace ℝ (Fin d) := (2 * Real.sqrt d) • EuclideanSpace.single i 1
  have hz : z.ofLp = (2 * Real.sqrt d) • basisVec i := by
    funext a
    simp [z, basisVec, PiLp.single_apply, Pi.single_apply]
  have hs : Real.sqrt d < dist (0 : Vec d) z.ofLp := by
    rw [hz, dist_zero_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hb : ‖(basisVec i : Vec d)‖ = 1 := by rw [basisVec, Pi.norm_single, norm_one]
    rw [hb, mul_one]
    have h : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos_of_pos (by exact_mod_cast hd)
    linarith
  have h := charFun_real_observation hP (driftL2 hP hd i) (fun j => drift j 0 i)
    (ae_driftL2 hP hd i) z
  change charFun μ z = _ at h
  simp only [drift_translate, zero_add] at h
  simp_rw [← Complex.ofReal_mul] at h
  rw [integral_complex_ofReal, integral_drift_mul_eq_zero hP hs, Complex.ofReal_zero] at h
  have hh := charFun_re_eq_integral_cos μ z
  rw [h, Complex.zero_re] at hh
  refine (integral_congr_ae (ae_of_all _ fun ξ => ?_)).trans hh.symm
  congr 1
  simp [z, real_inner_smul_right, EuclideanSpace.inner_single_right]

/-- A fixed fraction of the directional second spectral moment lies in a
bounded frequency ball, uniformly over all permitted shell laws. -/
theorem drift_band_lower (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ K v : ℝ, 0 < K ∧ 0 < v ∧
      ∀ (γ : ℝ) (P : ProbabilityMeasure (ShellSequence d))
        (hP : ShellLaw d γ cstar P) (i : Fin d),
        v ≤ ∫ ξ in {ξ : EuclideanSpace ℝ (Fin d) | ‖ξ‖ ≤ K}, (ξ i)^2
          ∂(shellSpectralMeasure hP (driftL2 hP (by omega : 1 ≤ d) i) : Measure _) := by
  obtain ⟨v₀, hv₀, hv⟩ := drift_variance_lower d hd cstar hcstar
  let C := (d : ℝ) * ((d : ℝ)*24)^2
  have hC : 0 < C := by dsimp [C]; positivity
  let K := Real.sqrt (4*C/v₀)
  have hK : 0 < K := Real.sqrt_pos_of_pos (by positivity)
  have hKs : K^2 = 4*C/v₀ := Real.sq_sqrt (by positivity)
  refine ⟨K, v₀/(4*d), hK, by positivity, ?_⟩
  intro γ P hP i
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := shellSpectralMeasure hP (driftL2 hP (by omega) i)
  let A : Set (EuclideanSpace ℝ (Fin d)) := {ξ | ‖ξ‖ ≤ K}
  have hA : MeasurableSet A := measurableSet_le continuous_norm.measurable measurable_const
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ => 1 - Real.cos (2 * Real.sqrt d * ξ i)
  have hg (ξ) : 0 ≤ g ξ := sub_nonneg.mpr (Real.cos_le_one _)
  have hg₂ (ξ) : g ξ ≤ 2 := by dsimp [g]; linarith [Real.neg_one_le_cos (2 * Real.sqrt d * ξ i)]
  have hgi : Integrable g μ := (integrable_const (2 : ℝ)).mono'
    (by unfold g; fun_prop) (ae_of_all _ fun ξ => by rw [Real.norm_of_nonneg (hg ξ)]; exact hg₂ ξ)
  have hcos := drift_cosine_zero hP (by omega : 1 ≤ d) i
  dsimp only at hcos
  have hcosi : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => Real.cos (2 * Real.sqrt d * ξ i)) μ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (ae_of_all _ fun ξ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have htotal : v₀ ≤ ∫ ξ, g ξ ∂μ := by
    unfold g
    rw [integral_sub (integrable_const _) hcosi, integral_const, smul_eq_mul, mul_one]
    change v₀ ≤ μ.real Set.univ - _ 
    rw [show (∫ ξ, Real.cos (2 * Real.sqrt d * ξ i) ∂μ) = 0 from hcos, sub_zero]
    change v₀ ≤ (shellSpectralMeasure hP (driftL2 hP (by omega) i) : Measure (EuclideanSpace ℝ (Fin d))).real Set.univ
    rw [shellSpectralMeasure, unitaryCoefficientMeasure_real_univ]
    exact hv γ P hP i
  have ⟨hI, hM⟩ := spectral_drift_moment hP (by omega : 1 ≤ d) i
  change Integrable (fun ξ => ‖ξ‖^2) μ at hI
  change (∫ ξ, ‖ξ‖^2 ∂μ) ≤ C at hM
  have htail : (∫ ξ in Aᶜ, g ξ ∂μ) ≤ v₀/2 := by
    calc
      _ ≤ ∫ ξ in Aᶜ, (2/K^2)*‖ξ‖^2 ∂μ := by
        apply setIntegral_mono_on hgi.integrableOn (hI.const_mul _).integrableOn hA.compl
        intro ξ hξ
        have hξ' : K < ‖ξ‖ := lt_of_not_ge hξ
        have hp := pow_le_pow_left₀ hK.le hξ'.le 2
        have hle : 2 ≤ (2/K^2)*‖ξ‖^2 := by
          rw [div_mul_eq_mul_div]
          apply (le_div_iff₀ (sq_pos_of_pos hK)).mpr
          linarith
        exact (hg₂ ξ).trans hle
      _ ≤ (2/K^2) * C := by
        rw [integral_const_mul]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (setIntegral_le_integral hI (ae_of_all _ fun ξ => sq_nonneg ‖ξ‖)).trans hM
      _ = _ := by rw [hKs]; field_simp; norm_num
  have hmain : v₀/2 ≤ ∫ ξ in A, g ξ ∂μ := by
    rw [← integral_add_compl hA hgi] at htotal
    linarith
  have hcoord := (spectral_drift_coordinate_moment hP (by omega : 1 ≤ d) i i).1
  have hc : (∫ ξ in A, g ξ ∂μ) ≤ (2*d : ℝ) * ∫ ξ in A, (ξ i)^2 ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono hgi.integrableOn (hcoord.const_mul _).integrableOn
    intro ξ
    have hh := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.sqrt d * ξ i)
    have he : (2 * Real.sqrt d * ξ i)^2 / 2 = (2*d : ℝ) * (ξ i)^2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      ring
    rw [he] at hh
    dsimp [g]
    linarith
  change v₀/(4*d) ≤ ∫ ξ in A, (ξ i)^2 ∂μ
  apply (div_le_iff₀ (by positivity : 0 < 4 * (d : ℝ))).mpr
  linarith

end
end SpontaneousStochasticity.Sharp.Spectrum
