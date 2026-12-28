module

public import SpontaneousStochasticity.EuclideanProjection.FourierTests
public import SpontaneousStochasticity.EuclideanProjection.DirichletSpaces
import SpontaneousStochasticity.EuclideanProjection.CutoffTests

/-!
# Compact test identities in the Fourier domain

We transport the spatial coordinates to the Euclidean Fourier domain, whose
Lebesgue measure is the push-forward of the product Lebesgue measure.
-/

public section

namespace SpontaneousStochasticity.EuclideanProjection

open Homogenization MeasureTheory Filter
open scoped ENNReal FourierTransform LineDeriv SchwartzMap Topology

noncomputable section

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

private def projectionComplexField {d : ℕ} (g : Vec d → ℝ)
    (hg : MemLp g 2 volume) : ProjectionComplexL2 d :=
  (Complex.ofRealCLM.comp_memLp'
    (hg.comp_measurePreserving (PiLp.volume_preserving_ofLp (Fin d)))).toLp
      (fun ξ : E d => (g ξ.ofLp : ℂ))

private theorem coe_projectionComplexField {d : ℕ} (g : Vec d → ℝ) (hg : MemLp g 2 volume) :
    projectionComplexField g hg =ᵐ[volume] fun ξ => (g ξ.ofLp : ℂ) :=
  MemLp.coeFn_toLp _

/-- Scalar Fourier transform of a real spatial L² representative. -/
def projectionScalarFourier {d : ℕ} (g : Vec d → ℝ) (hg : MemLp g 2 volume) :
    ProjectionComplexL2 d :=
  𝓕 (projectionComplexField g hg)

theorem projectionScalarFourier_congr {d : ℕ} {g h : Vec d → ℝ}
    (hg : MemLp g 2 volume) (hh : MemLp h 2 volume) (he : g =ᵐ[volume] h) :
    projectionScalarFourier g hg = projectionScalarFourier h hh := by
  apply congrArg (fun a : ProjectionComplexL2 d => 𝓕 a)
  apply Lp.ext
  filter_upwards [coe_projectionComplexField g hg, coe_projectionComplexField h hh,
    he.comp_tendsto (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.tendsto_ae] with ξ h₁ h₂ h₃
  rw [h₁, h₂]
  exact congrArg Complex.ofReal h₃

theorem projectionScalarFourier_zero {d : ℕ} :
    projectionScalarFourier (0 : Vec d → ℝ) MemLp.zero = 0 := by
  have hz : projectionComplexField (0 : Vec d → ℝ) MemLp.zero = 0 := by
    apply Lp.ext
    filter_upwards [coe_projectionComplexField (0 : Vec d → ℝ) MemLp.zero,
      Lp.coeFn_zero ℂ 2 (volume : Measure (E d))] with ξ h₁ h₂
    simpa only [Pi.zero_apply, Complex.ofReal_zero] using h₁.trans h₂.symm
  rw [projectionScalarFourier, hz]
  exact map_zero (Lp.fourierTransformₗᵢ (E d) ℂ)

theorem projectionScalarFourier_sub {d : ℕ} {g h : Vec d → ℝ}
    (hg : MemLp g 2 volume) (hh : MemLp h 2 volume) :
    projectionScalarFourier (g - h) (hg.sub hh) =
      projectionScalarFourier g hg - projectionScalarFourier h hh := by
  let L := Lp.fourierTransformₗᵢ (E d) ℂ
  change L (projectionComplexField (g - h) (hg.sub hh)) =
    L (projectionComplexField g hg) - L (projectionComplexField h hh)
  rw [← map_sub]
  apply congrArg L
  apply Lp.ext
  filter_upwards [coe_projectionComplexField (g - h) (hg.sub hh), coe_projectionComplexField g hg,
    coe_projectionComplexField h hh, Lp.coeFn_sub (projectionComplexField g hg)
      (projectionComplexField h hh)] with ξ h₁ h₂ h₃ h₄
  rw [h₁, h₄]
  simp only [Pi.sub_apply, h₂, h₃, Complex.ofReal_sub]

/-- Every Euclidean coordinate of a spatial L² field belongs to scalar L². -/
theorem memLp_projectionCoordinate {d : ℕ} (f : SpatialVectorL2 d) (i : Fin d) :
    MemLp (fun x => f x i) 2 volume :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).comp_memLp' (Lp.memLp f)

/-- The L² Fourier transform of a vector field's coordinate in the standard basis. -/
@[expose] def projectionFourierCoordinate {d : ℕ} (f : SpatialVectorL2 d) (i : Fin d) :
    ProjectionComplexL2 d :=
  projectionScalarFourier (fun x => f x i) (memLp_projectionCoordinate f i)

theorem projectionFourierCoordinate_sub {d : ℕ} (f g : SpatialVectorL2 d) (i : Fin d) :
    projectionFourierCoordinate (f - g) i =
      projectionFourierCoordinate f i - projectionFourierCoordinate g i := by
  have he : (fun x => (f - g) x i) =ᵐ[volume] (fun x => f x i) - (fun x => g x i) := by
    filter_upwards [Lp.coeFn_sub f g] with x hx
    exact congrArg (fun a : E d => a i) hx
  exact (projectionScalarFourier_congr _ _ he).trans (projectionScalarFourier_sub _ _)

private theorem summed_real_schwartz_pairings {d : ℕ} {ι : Type*} [Fintype ι]
    (g : ι → Vec d → ℝ) (hg : ∀ i, MemLp (g i) 2 volume) (k : ι → Fin d)
    (h : ∀ (φ : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∑ i, ∫ x, g i x * fderiv ℝ φ x (basisVec (k i)) ∂volume = 0)
    (φ : 𝓢(Vec d, ℝ)) :
    ∑ i, ∫ x, g i x * (∂_{basisVec (k i)} φ) x ∂volume = 0 := by
  obtain ⟨ψ, hs, hc, hlim⟩ := exists_compact_projectionTests volume (φ.smooth ⊤)
    (φ.memLp 2 volume)
  have ht := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
    hlim (basisVec (k i)) (g i) (hg i) (by
      simpa only [SchwartzMap.lineDerivOp_apply_eq_fderiv] using
        (∂_{basisVec (k i)} φ).memLp 2 volume)
  simp_rw [← SchwartzMap.lineDerivOp_apply_eq_fderiv] at ht
  have hz : Tendsto (fun n => ∑ i, ∫ x, g i x * fderiv ℝ (ψ n) x (basisVec (k i)) ∂volume)
      atTop (𝓝 0) := tendsto_const_nhds.congr' (Eventually.of_forall fun n => (h _ (hs n) (hc n)).symm)
  exact tendsto_nhds_unique ht hz

private theorem projection_postcomp_derivative {d : ℕ} (L : ℂ →L[ℝ] ℝ)
    (φ : 𝓢(Vec d, ℂ)) (v x : Vec d) :
    (∂_{v} (φ.postcompCLM L)) x = L ((∂_{v} φ) x) := by
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  exact congrArg (fun D : Vec d →L[ℝ] ℝ => D v)
    ((L.hasFDerivAt.comp x (φ.differentiable x).hasFDerivAt).fderiv)

private theorem summed_complex_schwartz_pairings {d : ℕ} {ι : Type*} [Fintype ι]
    (g : ι → Vec d → ℝ) (hg : ∀ i, MemLp (g i) 2 volume) (k : ι → Fin d)
    (h : ∀ (φ : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∑ i, ∫ x, g i x * fderiv ℝ φ x (basisVec (k i)) ∂volume = 0)
    (φ : 𝓢(Vec d, ℂ)) :
    ∑ i, ∫ x, (∂_{basisVec (k i)} φ) x * (g i x : ℂ) ∂volume = 0 := by
  have hInt (i : ι) : Integrable (fun x => (∂_{basisVec (k i)} φ) x * (g i x : ℂ)) volume :=
    ((∂_{basisVec (k i)} φ).memLp 2 volume).integrable_mul
      (Complex.ofRealCLM.comp_memLp' (hg i))
  have hr := summed_real_schwartz_pairings g hg k h (φ.postcompCLM Complex.reCLM)
  have hi := summed_real_schwartz_pairings g hg k h (φ.postcompCLM Complex.imCLM)
  have hre (i : ι) :
      (∫ x, (∂_{basisVec (k i)} φ) x * (g i x : ℂ) ∂volume).re =
        ∫ x, g i x * (∂_{basisVec (k i)} (φ.postcompCLM Complex.reCLM)) x ∂volume := by
    change Complex.reCLM _ = _
    rw [← Complex.reCLM.integral_comp_comm (hInt i)]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    change ((∂_{basisVec (k i)} φ) x * (g i x : ℂ)).re =
      g i x * (∂_{basisVec (k i)} (φ.postcompCLM Complex.reCLM)) x
    rw [projection_postcomp_derivative]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.reCLM_apply, mul_comm _ (g i x)]
  have him (i : ι) :
      (∫ x, (∂_{basisVec (k i)} φ) x * (g i x : ℂ) ∂volume).im =
        ∫ x, g i x * (∂_{basisVec (k i)} (φ.postcompCLM Complex.imCLM)) x ∂volume := by
    change Complex.imCLM _ = _
    rw [← Complex.imCLM.integral_comp_comm (hInt i)]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    change ((∂_{basisVec (k i)} φ) x * (g i x : ℂ)).im =
      g i x * (∂_{basisVec (k i)} (φ.postcompCLM Complex.imCLM)) x
    rw [projection_postcomp_derivative]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      Complex.imCLM_apply, mul_comm _ (g i x)]
  apply Complex.ext
  · simpa only [Complex.zero_re, Complex.re_sum, hre] using! hr
  · simpa only [Complex.zero_im, Complex.im_sum, him] using! hi

/-- A real compact-test identity in the spatial coordinates becomes a
pointwise frequency identity for the scalar Fourier transforms. -/
theorem ae_sum_coordinate_smul_fourier_eq_zero {d : ℕ} {ι : Type*} [Fintype ι]
    (g : ι → Vec d → ℝ) (hg : ∀ i, MemLp (g i) 2 volume) (k : ι → Fin d)
    (h : ∀ (φ : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∑ i, ∫ x, g i x * fderiv ℝ φ x (basisVec (k i)) ∂volume = 0) :
    ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∑ i, ξ (k i) • projectionScalarFourier (g i) (hg i) ξ = 0 := by
  let t : Vec d ≃L[ℝ] E d := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  have ht : MeasurePreserving t volume volume := PiLp.volume_preserving_toLp (Fin d)
  let v : ι → E d := fun i => t (basisVec (k i))
  have he (ξ : E d) (i : ι) : inner ℝ ξ (v i) = ξ (k i) := by
    change inner ℝ ξ (EuclideanSpace.single (k i) 1) = _
    simp only [EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul]
  have hpair (φ : 𝓢(E d, ℂ)) :
      ∑ i, ∫ ξ, (∂_{v i} φ) ξ * projectionComplexField (g i) (hg i) ξ ∂volume = 0 := by
    let ψ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ t φ
    refine (Finset.sum_congr rfl fun i _ => ?_).trans
      (summed_complex_schwartz_pairings g hg k h ψ)
    have hcomp (x : Vec d) : (∂_{basisVec (k i)} ψ) x = (∂_{v i} φ) (t x) := by
      rw [SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv]
      rfl
    rw [← ht.integral_comp t.toHomeomorph.measurableEmbedding]
    apply integral_congr_ae
    filter_upwards [(coe_projectionComplexField (g i) (hg i)).comp_tendsto
      ht.quasiMeasurePreserving.tendsto_ae] with x hx
    change projectionComplexField (g i) (hg i) (t x) = (g i x : ℂ) at hx
    rw [hcomp, hx]
  filter_upwards [ae_sum_inner_smul_fourier_eq_zero (fun i => projectionComplexField (g i) (hg i))
    v hpair] with ξ hξ
  simpa only [projectionScalarFourier, he] using hξ

end

end SpontaneousStochasticity.EuclideanProjection
