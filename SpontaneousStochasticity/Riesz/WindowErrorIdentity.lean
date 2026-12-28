module

public import SpontaneousStochasticity.Riesz.WindowedOrbitFourier
import SpontaneousStochasticity.Riesz.CyclicMultiplier
import SpontaneousStochasticity.Riesz.SpectralCommutation

/-! # Plancherel reduction of a windowed multiplier error

On each scalar matrix entry, the normalized squared L² error is an
integral of the squared symbol difference against the window transform
and the diagonal stationary spectral measure.
-/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory TranslationSpectral
open scoped ENNReal FourierTransform ComplexInnerProductSpace RealInnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A bounded Euclidean Fourier multiplier on Hilbert-valued L². -/
noncomputable def rieszSpatialMultiplier {b : E → ℂ} (hb : Measurable b)
    {B : ℝ} (hB : ∀ w, ‖b w‖ ≤ B) :
    Lp H 2 (volume : Measure E) →L[ℂ] Lp H 2 (volume : Measure E) :=
  let hbTop := memLp_top_of_bound hb.aestronglyMeasurable B (ae_of_all volume hB)
  let L := (Lp.fourierTransformₗᵢ E H).toLinearIsometry.toContinuousLinearMap
  let Linv := (Lp.fourierTransformₗᵢ E H).symm.toLinearIsometry.toContinuousLinearMap
  Linv.comp (((ContinuousLinearMap.lsmul ℂ ℂ).holderL (volume : Measure E) ∞ 2 2
    (hbTop.toLp b)).comp L)

theorem ae_fourier_rieszSpatialMultiplier {b : E → ℂ} (hb : Measurable b)
    {B : ℝ} (hB : ∀ w, ‖b w‖ ≤ B) (F : Lp H 2 (volume : Measure E)) :
    ((𝓕 (rieszSpatialMultiplier hb hB F) : Lp H 2 (volume : Measure E)) : E → H)
      =ᵐ[volume] fun w => b w • (𝓕 F) w := by
  let hbTop := memLp_top_of_bound hb.aestronglyMeasurable B (ae_of_all volume hB)
  let M := (ContinuousLinearMap.lsmul ℂ ℂ (E := H)).holderL (volume : Measure E) ∞ 2 2 (hbTop.toLp b)
  change ((𝓕 (𝓕⁻ (M (𝓕 F))) : Lp H 2 (volume : Measure E)) : E → H) =ᵐ[volume] _
  rw [FourierTransform.fourier_fourierInv_eq]
  filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ (E := H)).coeFn_holder
    (r := 2) (hbTop.toLp b) (𝓕 F), hbTop.coeFn_toLp] with w h₁ h₂
  exact h₁.trans (congrArg (fun c : ℂ => c • (𝓕 F) w) h₂)

variable (U : E → H ≃ₗᵢ[ℂ] H)
  (hzero : ∀ f, U 0 f = f) (hadd : ∀ x y f, U (x + y) f = U x (U y f))
  (hcont : ∀ f, Continuous fun x => U x f)

private theorem fourier_window_stationaryMultiplier
    {χ : E → ℂ} (hχ : Integrable χ)
    (a : E → ℂ) (ha : Measurable a) {A : ℝ} (hA : ∀ ξ, ‖a ξ‖ ≤ A)
    (f : H) (w : E) :
    𝓕 (fun x => χ x • U x (unitaryBoundedMultiplier U hzero hadd hcont a ha hA f)) w =
      unitaryBoundedMultiplier U hzero hadd hcont a ha hA (𝓕 (fun x => χ x • U x f) w) := by
  let M := unitaryBoundedMultiplier U hzero hadd hcont a ha hA
  have hc (x : E) : U x (M f) = M (U x f) :=
    intertwines_unitaryBoundedMultiplier hzero hadd hcont hzero hadd hcont
      (U x).toContinuousLinearEquiv.toContinuousLinearMap
      (fun y v => by change U x (U y v) = U y (U x v); rw [← hadd, ← hadd, add_comm x y])
      a ha hA f
  simp only [Real.fourier_eq]
  change _ = M _
  have hI : Integrable (fun x : E => Real.fourierChar (-⟪x, w⟫) • (χ x • U x f)) := by
    refine (Real.fourierIntegral_convergent_iff w).2 ?_
    have h := (hχ.norm.mul_const ‖f‖)
    refine h.mono (hχ.aestronglyMeasurable.smul (hcont f).aestronglyMeasurable) ?_
    exact ae_of_all _ fun x => by
      rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  rw [← M.integral_comp_comm hI]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change Real.fourierChar (-⟪x, w⟫) • (χ x • U x (M f)) =
    M (Real.fourierChar (-⟪x, w⟫) • (χ x • U x f))
  rw [Circle.smul_def, Circle.smul_def, map_smul, map_smul, hc]

omit [CompleteSpace H] in
/-- The squared Hilbert-space L² norm is the integral of the squared pointwise norm. -/
theorem norm_sq_rieszSpatialL2 (F : Lp H 2 (volume : Measure E)) :
    ‖F‖ ^ 2 = ∫ w, ‖F w‖ ^ 2 := by
  apply Complex.ofReal_injective
  have he : (↑(‖F‖ ^ 2) : ℂ) = ⟪F, F⟫ :=
    (Complex.ofReal_pow ‖F‖ 2).trans (inner_self_eq_norm_sq_to_K F).symm
  rw [he, L2.inner_def, ← integral_complex_ofReal]
  exact integral_congr_ae (ae_of_all _ fun w =>
    (inner_self_eq_norm_sq_to_K (F w)).trans (Complex.ofReal_pow ‖F w‖ 2).symm)

/-- Normalized window error for a scalar entry of a stationary multiplier.
For an indicator window, take the normalization to be its volume. The
symbols are in spatial and stationary coordinates, respectively. -/
theorem norm_sq_rieszWindowError_div (χ : E → ℂ) (h₁ : Integrable χ) (h₂ : MemLp χ 2 volume)
    (a b : E → ℂ) (ha : Measurable a) (hb : Measurable b) {A B : ℝ}
    (hA : ∀ ξ, ‖a ξ‖ ≤ A) (hB : ∀ w, ‖b w‖ ≤ B) (f : H) (V : ℝ) :
    ‖rieszSpatialMultiplier hb hB (rieszWindowedOrbit U f (hcont f) χ h₂) -
      rieszWindowedOrbit U (unitaryBoundedMultiplier U hzero hadd hcont a ha hA f)
        (hcont _) χ h₂‖ ^ 2 / V =
      (∫ w, ∫ ξ, ‖(b w - a ξ) * 𝓕 χ (w - (2 * Real.pi)⁻¹ • ξ)‖ ^ 2
        ∂(unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure E)) / V := by
  congr 1
  let M := unitaryBoundedMultiplier U hzero hadd hcont a ha hA
  let F := rieszWindowedOrbit U f (hcont f) χ h₂
  let G := rieszWindowedOrbit U (M f) (hcont _) χ h₂
  have hFourier (u v : Lp H 2 (volume : Measure E)) :
      𝓕 (u - v) = (𝓕 u : Lp H 2 (volume : Measure E)) - 𝓕 v :=
    (Lp.fourierTransformₗᵢ E H).map_sub _ _
  rw [← Lp.norm_fourier_eq (rieszSpatialMultiplier hb hB F - G),
    hFourier, norm_sq_rieszSpatialL2]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (𝓕 (rieszSpatialMultiplier hb hB F)) (𝓕 G),
    ae_fourier_rieszSpatialMultiplier hb hB F,
    ae_fourier_rieszWindowedOrbit U hcont χ h₁ h₂ f,
    ae_fourier_rieszWindowedOrbit U hcont χ h₁ h₂ (M f)] with w hsub hbF hF hG
  rw [hsub, Pi.sub_apply, hbF, hF, hG, fourier_window_stationaryMultiplier U hzero hadd hcont h₁]
  let μ : Measure E := unitaryCoefficientMeasure U hzero hadd f (hcont f)
  let k := fun ξ => 𝓕 χ (w - (2 * Real.pi)⁻¹ • ξ)
  obtain ⟨hk, hspec⟩ := fourier_rieszWindowedOrbit_integral U hzero hadd hcont χ h₁ f w
  have haTop : MemLp a ∞ μ := memLp_top_of_bound ha.aestronglyMeasurable A (ae_of_all _ hA)
  have hak : MemLp (fun ξ => a ξ * k ξ) 2 μ :=
    (ContinuousLinearMap.mul ℂ ℂ).memLp_of_bilin 2 haTop hk
  have hbk : MemLp (fun ξ => b w * k ξ) 2 μ := hk.const_mul (b w)
  have hprod : MemLp (fun ξ => (b w - a ξ) * k ξ) 2 μ := by
    convert hbk.sub hak using 1
    funext ξ
    exact sub_mul _ _ _
  rw [hspec, unitaryBoundedMultiplier_spectralApply U hzero hadd hcont f a k ha hA hk hak]
  have hfinal :
      b w • unitarySpectralApply U hzero hadd hcont f k hk -
        unitarySpectralApply U hzero hadd hcont f _ hak =
        unitarySpectralApply U hzero hadd hcont f _ hprod := by
    simp only [unitarySpectralApply, ← map_smul, ← map_sub]
    congr 1
    change b w • hk.toLp k - hak.toLp _ = hprod.toLp _
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (b w • hk.toLp k) (hak.toLp _),
      Lp.coeFn_smul (b w) (hk.toLp k), hk.coeFn_toLp, hak.coeFn_toLp, hprod.coeFn_toLp]
      with ξ h₁' h₂' h₃' h₄' h₅'
    rw [h₁', Pi.sub_apply, h₂', Pi.smul_apply, h₃', h₄', h₅', sub_mul]
    rfl
  rw [hfinal, norm_sq_unitarySpectralApply]

end SpontaneousStochasticity.Riesz
