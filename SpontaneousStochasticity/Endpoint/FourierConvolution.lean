module

public import Mathlib.Analysis.Fourier.LpSpace
import SpontaneousStochasticity.Endpoint.Young
import SpontaneousStochasticity.Fractional.BesselNorm
import Mathlib.Analysis.Fourier.Convolution

/-! # The Fourier multiplier of convolution by a compact real kernel on L² -/

public section

namespace SpontaneousStochasticity.Endpoint

open Function MeasureTheory FourierTransform
open scoped ENNReal Convolution SchwartzMap ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

local notation "L²" => Lp (α := E) ℂ 2 volume
local notation "mulℝ" => ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)
local notation "mulℂ" => ContinuousLinearMap.lsmul ℂ ℂ (E := ℂ)

omit [SecondCountableTopology E] in
private theorem norm_fourier_ofReal_le (a : E → ℝ) (x : E) :
    ‖𝓕 (Complex.ofReal ∘ a) x‖ ≤ ∫ y, ‖a y‖ ∂volume := by
  rw [Real.fourier_eq]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [Circle.norm_smul, Function.comp_apply, Complex.norm_real]

private theorem memLp_convolution {a : E → ℝ} (ha : Continuous a) (hc : HasCompactSupport a)
    (u : L²) : MemLp (a ⋆[mulℝ, volume] (u : E → ℂ)) 2 volume := by
  have haI : Integrable a volume := ha.integrable_of_hasCompactSupport hc
  have hu := Lp.stronglyMeasurable u
  have hmeas := ha.aestronglyMeasurable.convolution (μ := volume) mulℝ hu.aestronglyMeasurable
  have hA := haI.hasFiniteIntegral.ne
  have hU : (∫⁻ y : E, ‖u y‖ₑ ^ (2 : ℕ) ∂volume) < ⊤ := by
    rw [Fractional.lintegral_enorm_sq_eq_eLpNorm_sq _ _ hu.aestronglyMeasurable]
    finiteness
  have h := (lintegral_convolution_enorm_sq_le ha.stronglyMeasurable hu hA).trans_lt
    (ENNReal.mul_lt_top (by finiteness) hU)
  rw [Fractional.lintegral_enorm_sq_eq_eLpNorm_sq _ _ hmeas] at h
  refine memLp_iff.mpr (lt_top_iff_ne_top.mpr ?_)
  intro he
  exact h.ne (by rw [he]; simp)

private noncomputable def convolutionLp {a : E → ℝ} (ha : Continuous a) (hc : HasCompactSupport a)
    (u : L²) : L² :=
  (memLp_convolution ha hc u).toLp (a ⋆[mulℝ, volume] (u : E → ℂ))

private theorem coe_convolutionLp {a : E → ℝ} (ha : Continuous a) (hc : HasCompactSupport a)
    (u : L²) : (convolutionLp ha hc u : E → ℂ) =ᵐ[volume] a ⋆[mulℝ, volume] (u : E → ℂ) :=
  (memLp_convolution ha hc u).coeFn_toLp

private theorem convolutionLp_norm_le {a : E → ℝ} (ha : Continuous a) (hc : HasCompactSupport a)
    (u : L²) : ‖convolutionLp ha hc u‖ ≤ (∫ y, ‖a y‖ ∂volume) * ‖u‖ := by
  have haI : Integrable a volume := ha.integrable_of_hasCompactSupport hc
  have hA : (∫⁻ y, ‖a y‖ₑ ∂volume) = ENNReal.ofReal (∫ y, ‖a y‖ ∂volume) := by
    rw [ofReal_integral_eq_lintegral_ofReal haI.norm (ae_of_all _ fun _ => norm_nonneg _)]
    simp only [ofReal_norm]
  have h := lintegral_convolution_enorm_sq_le ha.stronglyMeasurable (Lp.stronglyMeasurable u)
    haI.hasFiniteIntegral.ne
  have hc' := coe_convolutionLp ha hc u
  have hsq := lintegral_congr_ae (hc'.mono fun y hy => congrArg (fun z : ℂ => ‖z‖ₑ ^ (2 : ℕ)) hy)
  rw [← hsq, Fractional.lintegral_enorm_sq_eq_eLpNorm_sq _ _ (Lp.aestronglyMeasurable _),
    Fractional.lintegral_enorm_sq_eq_eLpNorm_sq _ _ (Lp.aestronglyMeasurable _),
    ← Lp.enorm_def, ← Lp.enorm_def, ← ofReal_norm, ← ofReal_norm, hA, ← mul_pow,
    ← ENNReal.ofReal_mul (integral_nonneg fun _ => norm_nonneg _)] at h
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast,
    ENNReal.rpow_le_rpow_iff (by norm_num)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

private noncomputable def convolutionCLM {a : E → ℝ} (ha : Continuous a) (hc : HasCompactSupport a) :
    L² →L[ℝ] L² := by
  let T : L² →ₗ[ℝ] L² :=
    { toFun := convolutionLp ha hc
      map_add' := fun u v => by
        apply Lp.ext
        have hconv (w : L²) : ConvolutionExists a (w : E → ℂ) mulℝ volume := fun x =>
          hc.convolutionExists_left mulℝ ha ((Lp.memLp w).locallyIntegrable (by norm_num)) x
        filter_upwards [coe_convolutionLp ha hc (u + v), coe_convolutionLp ha hc u,
          coe_convolutionLp ha hc v, Lp.coeFn_add (convolutionLp ha hc u) (convolutionLp ha hc v)]
          with x h₁ h₂ h₃ h₄
        rw [h₁, h₄]
        change _ = convolutionLp ha hc u x + convolutionLp ha hc v x
        rw [h₂, h₃,
          convolution_congr mulℝ Filter.EventuallyEq.rfl (Lp.coeFn_add u v),
          (hconv u).distrib_add (hconv v)]
        rfl
      map_smul' := fun r u => by
        apply Lp.ext
        filter_upwards [coe_convolutionLp ha hc (r • u), coe_convolutionLp ha hc u,
          Lp.coeFn_smul r (convolutionLp ha hc u)] with x h₁ h₂ h₃
        change convolutionLp ha hc (r • u) x = (r • convolutionLp ha hc u) x
        rw [h₁, h₃]
        change _ = r • convolutionLp ha hc u x
        rw [h₂, convolution_congr mulℝ Filter.EventuallyEq.rfl (Lp.coeFn_smul r u),
          convolution_smul]
        rfl }
  exact T.mkContinuous (∫ y, ‖a y‖ ∂volume) (convolutionLp_norm_le ha hc)

omit [SecondCountableTopology E] in
private theorem memLp_fourier_mul {a : E → ℝ} (ha : Integrable a volume) (u : L²) :
    MemLp (fun x => 𝓕 (Complex.ofReal ∘ a) x * u x) 2 volume := by
  have hc : Continuous (𝓕 (Complex.ofReal ∘ a)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ ha.ofReal
  apply (Lp.memLp u).of_le_mul (hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))
  filter_upwards with x
  change ‖𝓕 (Complex.ofReal ∘ a) x * u x‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_fourier_ofReal_le a x) (norm_nonneg _)

private noncomputable def fourierMulLp {a : E → ℝ} (ha : Integrable a volume) (u : L²) : L² :=
  (memLp_fourier_mul ha u).toLp (fun x => 𝓕 (Complex.ofReal ∘ a) x * u x)

omit [SecondCountableTopology E] in
private theorem coe_fourierMulLp {a : E → ℝ} (ha : Integrable a volume) (u : L²) :
    (fourierMulLp ha u : E → ℂ) =ᵐ[volume] fun x => 𝓕 (Complex.ofReal ∘ a) x * u x :=
  (memLp_fourier_mul ha u).coeFn_toLp

private noncomputable def fourierMulCLM {a : E → ℝ} (ha : Integrable a volume) : L² →L[ℝ] L² := by
  let T : L² →ₗ[ℝ] L² :=
    { toFun := fourierMulLp ha
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [coe_fourierMulLp ha (u + v), coe_fourierMulLp ha u, coe_fourierMulLp ha v,
          Lp.coeFn_add u v, Lp.coeFn_add (fourierMulLp ha u) (fourierMulLp ha v)]
            with x h₁ h₂ h₃ h₄ h₅
        rw [h₁, h₅, h₄]
        change _ * (u x + v x) = fourierMulLp ha u x + fourierMulLp ha v x
        rw [h₂, h₃, mul_add]
      map_smul' := fun r u => by
        apply Lp.ext
        filter_upwards [coe_fourierMulLp ha (r • u), coe_fourierMulLp ha u,
          Lp.coeFn_smul r u, Lp.coeFn_smul r (fourierMulLp ha u)] with x h₁ h₂ h₃ h₄
        change fourierMulLp ha (r • u) x = (r • fourierMulLp ha u) x
        rw [h₁, h₄, h₃]
        change _ * (r • u x) = r • fourierMulLp ha u x
        rw [h₂, mul_smul_comm] }
  refine T.mkContinuous (∫ y, ‖a y‖ ∂volume) fun u => ?_
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coe_fourierMulLp ha u] with x hx
  rw [show (T u : L²) x = 𝓕 (Complex.ofReal ∘ a) x * u x from hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_fourier_ofReal_le a x) (norm_nonneg _)

/-- Convolution with a smooth compact real kernel, viewed on L², has
the expected pointwise Fourier multiplier almost everywhere. -/
theorem exists_convolutionLp_fourier_ae {a : E → ℝ} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (u : L²) :
    ∃ w : L², (w : E → ℂ) =ᵐ[volume] a ⋆[mulℝ, volume] (u : E → ℂ) ∧
      (𝓕 w : L²) =ᵐ[volume] fun x : E => 𝓕 (Complex.ofReal ∘ a) x * (𝓕 u) x := by
  let A := convolutionCLM ha.continuous hc
  let H := fourierMulCLM (ha.continuous.integrable_of_hasCompactSupport hc)
  let T := ((Lp.fourierTransformₗᵢ E ℂ).toContinuousLinearEquiv.restrictScalars ℝ).toContinuousLinearMap
  let aS : 𝓢(E, ℂ) := (hc.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp ha)
  have haS : (aS : E → ℂ) = Complex.ofReal ∘ a := rfl
  have hconv (φ : 𝓢(E, ℂ)) : A (φ.toLp 2 volume) =
      (SchwartzMap.convolution mulℂ aS φ).toLp 2 volume := by
    apply Lp.ext
    have hh := coe_convolutionLp ha.continuous hc (φ.toLp 2 volume)
    change (A (φ.toLp 2 volume) : E → ℂ) =ᵐ[volume] _ at hh
    filter_upwards [hh, (SchwartzMap.convolution mulℂ aS φ).coeFn_toLp 2 volume] with x h₁ h₂
    rw [h₁, h₂, convolution_congr mulℝ Filter.EventuallyEq.rfl (φ.coeFn_toLp 2 volume),
      SchwartzMap.convolution_apply]
    apply integral_congr_ae
    filter_upwards with y
    change a y • φ (x - y) = aS y * φ (x - y)
    rw [show aS y = Complex.ofReal (a y) from rfl, Complex.real_smul]
  have hd := SchwartzMap.denseRange_toLpCLM (F := ℂ) (E := E)
    (μ := volume) (p := 2) ENNReal.ofNat_ne_top
  have hmain : T ∘L A = H ∘L T := by
    apply ContinuousLinearMap.ext_on (hd.mono Submodule.subset_span)
    rintro x ⟨φ, rfl⟩
    change (𝓕 (A (φ.toLp 2 volume)) : L²) = H (𝓕 (φ.toLp 2 volume))
    rw [hconv, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
    apply Lp.ext
    have hh := coe_fourierMulLp (ha.continuous.integrable_of_hasCompactSupport hc) ((𝓕 φ).toLp 2 volume)
    change (H ((𝓕 φ).toLp 2 volume) : E → ℂ) =ᵐ[volume] _ at hh
    filter_upwards [hh, (𝓕 φ).coeFn_toLp 2 volume,
      (𝓕 (SchwartzMap.convolution mulℂ aS φ)).coeFn_toLp 2 volume] with y h₁ h₂ h₃
    rw [h₃, h₁, h₂, SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply,
      SchwartzMap.fourier_coe, haS]
    rfl
  refine ⟨A u, coe_convolutionLp ha.continuous hc u, ?_⟩
  have h := congrArg (fun S : L² →L[ℝ] L² => S u) hmain
  change 𝓕 (A u) = H (𝓕 u) at h
  rw [h]
  exact coe_fourierMulLp (ha.continuous.integrable_of_hasCompactSupport hc) (𝓕 u)

end SpontaneousStochasticity.Endpoint
