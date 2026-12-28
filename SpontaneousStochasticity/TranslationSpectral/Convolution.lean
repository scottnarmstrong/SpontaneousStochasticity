module

public import SpontaneousStochasticity.TranslationSpectral.SpectralCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Convolution in the unitary spectral calculus

The Bochner integral of translated vectors is computed inside one cyclic
L² space. Testing by characters reduces the equality to scalar Fubini.
-/

public section

namespace SpontaneousStochasticity.TranslationSpectral

open MeasureTheory BoundedContinuousFunction Filter
open scoped ENNReal Topology ComplexConjugate

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem continuous_shellKernel :
    Continuous (fun p : E × E => innerProbChar p.2 p.1) := by
  simp only [innerProbChar_apply]
  fun_prop

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem norm_shellKernel (x ξ : E) : ‖innerProbChar x ξ‖ = 1 := by
  rw [innerProbChar_apply, Complex.norm_exp_ofReal_mul_I]

private theorem continuous_shellSymbol {φ : E → ℂ} (hφ : Integrable φ) :
    Continuous (fun ξ : E => ∫ x, φ x * innerProbChar x ξ) := by
  apply continuous_iff_continuousAt.2
  intro ξ
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖φ x‖)
  · refine .of_forall fun η => hφ.aestronglyMeasurable.mul ?_
    exact (continuous_shellKernel.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact .of_forall fun η => ae_of_all _ fun x => by rw [norm_mul, norm_shellKernel, mul_one]
  · exact hφ.norm
  · exact ae_of_all _ fun x =>
      ((continuous_shellKernel.comp (continuous_id.prodMk continuous_const)).const_mul (φ x)).tendsto ξ

private theorem norm_shellSymbol_le {φ : E → ℂ} (ξ : E) :
    ‖∫ x, φ x * innerProbChar x ξ‖ ≤ ∫ x, ‖φ x‖ := by
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change ‖φ x * innerProbChar x ξ‖ = ‖φ x‖
    rw [norm_mul, norm_shellKernel, mul_one]

private theorem integrable_shell_test_kernel {φ : E → ℂ} (hφ : Integrable φ)
    (μ : Measure E) [IsFiniteMeasure μ] (t : E) :
    Integrable (fun p : E × E => φ p.1 * (conj (innerProbChar t p.2) * innerProbChar p.1 p.2))
      (volume.prod μ) := by
  refine (hφ.norm.comp_fst μ).mono ?_ (ae_of_all _ fun p => ?_)
  · exact hφ.aestronglyMeasurable.comp_fst.mul
      (((Complex.continuous_conj.comp ((innerProbChar t).continuous.comp continuous_snd)).mul
        (continuous_shellKernel.comp continuous_swap)).aestronglyMeasurable)
  · simp only [norm_mul, Complex.norm_conj, norm_shellKernel, mul_one, norm_norm, le_refl]

variable (U : E → H ≃ₗᵢ[ℂ] H)
  (hzero : ∀ v, U 0 v = v) (hadd : ∀ x y v, U (x + y) v = U x (U y v))
  (hcont : ∀ f, Continuous fun x => U x f)

open scoped ComplexInnerProductSpace

/-- Clause (iv) of the translation lemma in the positive Fourier phase convention. -/
theorem unitarySpectralApply_convolution (f : H) (φ : E → ℂ) (hφ : Integrable φ) :
    ∃ hm : MemLp (fun ξ => ∫ x, φ x * innerProbChar x ξ) 2
        (unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure E),
      unitarySpectralApply U hzero hadd hcont f _ hm = ∫ x, φ x • U x f := by
  let μ : Measure E := unitaryCoefficientMeasure U hzero hadd f (hcont f)
  let J : Lp ℂ 2 μ →ₗᵢ[ℂ] H := unitaryCyclicIsometry U hzero hadd f (hcont f)
  let m (ξ : E) := ∫ x, φ x * innerProbChar x ξ
  have hm : MemLp m 2 μ := MemLp.of_bound (continuous_shellSymbol hφ).aestronglyMeasurable
    (∫ x, ‖φ x‖) (ae_of_all _ (norm_shellSymbol_le (φ := φ)))
  refine ⟨hm, ?_⟩
  have hJ (x : E) : J (shellCharacterLp μ x) = U x f :=
    unitaryCyclicIsometry_character U hzero hadd f (hcont f) x
  let F (x : E) := φ x • shellCharacterLp μ x
  have hc : Continuous (shellCharacterLp μ) := by
    refine continuous_iff_continuousAt.2 fun x => J.isometry.tendsto_nhds_iff.mpr ?_
    simpa only [Function.comp_def, hJ] using (hcont f).tendsto x
  have hF : Integrable F := hφ.smul_bdd ‖f‖ hc.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [← J.norm_map, hJ, LinearIsometryEquiv.norm_map])
  have he (t : E) : ⟪shellCharacterLp μ t, hm.toLp m⟫ =
      ⟪shellCharacterLp μ t, ∫ x, F x⟫ := by
    rw [← integral_inner hF, L2.inner_def]
    calc
      _ = ∫ ξ, conj (innerProbChar t ξ) * m ξ ∂μ := by
        apply integral_congr_ae
        filter_upwards [ae_shellCharacterLp μ t, hm.coeFn_toLp] with ξ h₁ h₂
        rw [RCLike.inner_apply', h₁, h₂]
      _ = ∫ ξ, (∫ x, φ x * (conj (innerProbChar t ξ) * innerProbChar x ξ)) ∂μ := by
        apply integral_congr_ae (μ := μ)
          (f := fun ξ => conj (innerProbChar t ξ) * m ξ)
          (g := fun ξ => ∫ x, φ x * (conj (innerProbChar t ξ) * innerProbChar x ξ))
        exact ae_of_all _ fun ξ => by
          change conj (innerProbChar t ξ) * (∫ x, φ x * innerProbChar x ξ) = _
          rw [← integral_const_mul]
          apply integral_congr_ae
          exact ae_of_all _ fun x => mul_left_comm _ _ _
      _ = ∫ x, ∫ ξ, φ x * (conj (innerProbChar t ξ) * innerProbChar x ξ) ∂μ :=
        (integral_integral_swap
          (f := fun x ξ => φ x * (conj (innerProbChar t ξ) * innerProbChar x ξ))
          (integrable_shell_test_kernel hφ μ t)).symm
      _ = _ := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          change _ = ⟪shellCharacterLp μ t, φ x • shellCharacterLp μ x⟫
          rw [inner_smul_right, L2.inner_def, ← integral_const_mul]
          apply integral_congr_ae
          filter_upwards [ae_shellCharacterLp μ t, ae_shellCharacterLp μ x] with ξ h₁ h₂
          rw [RCLike.inner_apply', h₁, h₂]
  have hmaps : innerSL ℂ (hm.toLp m - ∫ x, F x) = 0 := by
    apply shellCharacterLp_ext
    intro x
    change ⟪hm.toLp m - ∫ y, F y, shellCharacterLp μ x⟫ = 0
    rw [← inner_conj_symm, inner_sub_right, he, sub_self, map_zero]
  have hdiff : hm.toLp m - ∫ x, F x = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    exact congrArg (fun L : Lp ℂ 2 μ →L[ℂ] ℂ => L (hm.toLp m - ∫ x, F x)) hmaps
  change J (hm.toLp m) = _
  rw [sub_eq_zero.mp hdiff]
  change J.toContinuousLinearMap (∫ x, F x) = _
  rw [← J.toContinuousLinearMap.integral_comp_comm hF]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change J (φ x • shellCharacterLp μ x) = φ x • U x f
    rw [map_smul, hJ]

end SpontaneousStochasticity.TranslationSpectral
