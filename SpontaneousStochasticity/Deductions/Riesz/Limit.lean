module

public import SpontaneousStochasticity.Deductions.Riesz.Holder
import all SpontaneousStochasticity.Deductions.Riesz.Holder
public import SpontaneousStochasticity.Riesz.HorizontalProjection
import SpontaneousStochasticity.Riesz.CenteredBoxFrequency
import SpontaneousStochasticity.Riesz.MultiplierReality
import all SpontaneousStochasticity.Riesz.ConstantVectors
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! # Limit of normalized cube pairings in Lemma 4.4 -/

public section

namespace SpontaneousStochasticity.Deductions.Riesz

open SpontaneousStochasticity.Riesz MeasureTheory Homogenization EuclideanProjection
open TranslationSpectral Filter
open scoped ENNReal Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open scoped ComplexInnerProductSpace FourierTransform ComplexConjugate

private theorem inner_orbit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : EuclideanSpace ℝ (Fin d) → H ≃ₗᵢ[ℂ] H)
    (hcont : ∀ f, Continuous fun x => U x f)
    {R : ℝ} (hR : R ≠ 0) (f g : H) :
    inner ℂ (orbit U hcont hR f) (orbit U hcont hR g) =
      (volume (cube d R)).toReal • inner ℂ f g := by
  let s := cube d R
  have hs := cubeMeas d R
  let χ := s.indicator (fun _ => (1 : ℂ))
  have h₂ : MemLp χ 2 volume := memLp_indicator_const 2 hs _ (Or.inr (cubeFin d hR))
  rw [L2.inner_def]
  have hi : (∫ x, s.indicator (fun _ => inner ℂ f g) x) = (volume s).toReal • inner ℂ f g := by
    rw [integral_indicator hs, setIntegral_const, measureReal_def]
  rw [← hi]
  apply integral_congr_ae
  filter_upwards [ae_rieszWindowedOrbit U f (hcont f) χ h₂,
    ae_rieszWindowedOrbit U g (hcont g) χ h₂] with x hf hg
  change inner ℂ (rieszWindowedOrbit U f (hcont f) χ h₂ x)
    (rieszWindowedOrbit U g (hcont g) χ h₂ x) = _
  rw [hf, hg]
  by_cases hx : x ∈ s
  · rw [show χ x = 1 from Set.indicator_of_mem hx _, one_smul, one_smul, Set.indicator_of_mem hx,
      LinearIsometryEquiv.inner_map_map]
  · rw [show χ x = 0 from Set.indicator_of_notMem hx _, zero_smul, zero_smul, Set.indicator_of_notMem hx,
      inner_zero_left]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private noncomputable def orbitLinear
    (U : Space d → H ≃ₗᵢ[ℂ] H) (hcont : ∀ f, Continuous fun x => U x f)
    {R : ℝ} (hR : R ≠ 0) : H →L[ℂ] Lp H 2 (volume : Measure (Space d)) := by
  let χ := (cube d R).indicator (fun _ => (1 : ℂ))
  have hs : MemLp χ 2 volume := memLp_indicator_const 2 (cubeMeas d R) _ (Or.inr (cubeFin d hR))
  let V := (volume (cube d R)).toReal
  let L : H →ₗ[ℂ] Lp H 2 (volume : Measure (Space d)) :=
    { toFun := orbit U hcont hR
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [ae_rieszWindowedOrbit U (f + g) (hcont _) χ hs,
          ae_rieszWindowedOrbit U f (hcont _) χ hs, ae_rieszWindowedOrbit U g (hcont _) χ hs,
          Lp.coeFn_add (orbit U hcont hR f) (orbit U hcont hR g)] with x h₁ h₂ h₃ h₄
        rw [h₄, Pi.add_apply]
        change rieszWindowedOrbit U (f + g) (hcont _) χ hs x =
          rieszWindowedOrbit U f (hcont _) χ hs x + rieszWindowedOrbit U g (hcont _) χ hs x
        rw [h₁, h₂, h₃, map_add, smul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [ae_rieszWindowedOrbit U (c • f) (hcont _) χ hs,
          ae_rieszWindowedOrbit U f (hcont _) χ hs,
          Lp.coeFn_smul c (orbit U hcont hR f)] with x h₁ h₂ h₃
        rw [RingHom.id_apply, h₃, Pi.smul_apply]
        change rieszWindowedOrbit U (c • f) (hcont _) χ hs x =
          c • rieszWindowedOrbit U f (hcont _) χ hs x
        rw [h₁, h₂, map_smul, smul_comm] }
  refine L.mkContinuous (Real.sqrt V) fun f => ?_
  have hre (x : H) : (inner ℂ x x).re = ‖x‖ ^ 2 := by
    have e : inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) :=
      (inner_self_eq_norm_sq_to_K x).trans (Complex.ofReal_pow ‖x‖ 2).symm
    rw [e, Complex.ofReal_re]
  have hre' (x : Lp H 2 (volume : Measure (Space d))) : (inner ℂ x x).re = ‖x‖ ^ 2 := by
    have e : inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) :=
      (inner_self_eq_norm_sq_to_K x).trans (Complex.ofReal_pow ‖x‖ 2).symm
    rw [e, Complex.ofReal_re]
  have h := congrArg Complex.re (inner_orbit U hcont hR f f)
  rw [hre', show ∀ z : ℂ, (V • z).re = V * z.re from fun z => Complex.reCLM.map_smul V z, hre] at h
  change ‖orbit U hcont hR f‖ ≤ _
  apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [h, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]

private theorem integrable_cubeFourierWeight (R : ℝ) (hR : R ≠ 0) :
    Integrable (fun w : Space d => ‖𝓕 ((cube d R).indicator (fun _ => (1 : ℂ))) w‖ ^ 2) := by
  let χ := (cube d R).indicator (fun _ => (1 : ℂ))
  have h₁ : Integrable χ := memLp_one_iff_integrable.mp
    (memLp_indicator_const 1 (cubeMeas d R) _ (Or.inr (cubeFin d hR)))
  have h₂ : MemLp χ 2 volume := memLp_indicator_const 2 (cubeMeas d R) _ (Or.inr (cubeFin d hR))
  exact (memLp_two_iff_integrable_sq_norm
    ((memLp_congr_ae (ae_fourier_memLp_two_of_integrable h₁ h₂)).mp
      (Lp.memLp (𝓕 (h₂.toLp χ)))).aestronglyMeasurable).mp
    ((memLp_congr_ae (ae_fourier_memLp_two_of_integrable h₁ h₂)).mp
      (Lp.memLp (𝓕 (h₂.toLp χ))))

private theorem integrable_cubePairIntegrand (R : ℝ) (hR : R ≠ 0) (i j : Fin d)
    (μ : Measure (Space d)) [IsFiniteMeasure μ] :
    Integrable (fun z : Space d × Space d => (euclideanGradientSymbol z.1 i j : ℂ) *
      (‖𝓕 ((cube d R).indicator (fun _ => (1 : ℂ))) (z.1 - (2 * Real.pi)⁻¹ • z.2)‖ ^ 2 : ℝ))
      (volume.prod μ) := by
  let W (w : Space d) := ‖𝓕 ((cube d R).indicator (fun _ => (1 : ℂ))) w‖ ^ 2
  have hW := integrable_cubeFourierWeight (d := d) R hR
  have hχ : Integrable ((cube d R).indicator (fun _ => (1 : ℂ))) :=
    memLp_one_iff_integrable.mp (memLp_indicator_const 1 (cubeMeas d R) _ (Or.inr (cubeFin d hR)))
  have hWm : Measurable W :=
    ((VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hχ).norm.pow 2).measurable
  let V (z : Space d × Space d) := W (z.1 - (2 * Real.pi)⁻¹ • z.2)
  have hc : Continuous (fun z : Space d × Space d => z.1 - (2 * Real.pi)⁻¹ • z.2) := by fun_prop
  have hV : Measurable V := hWm.comp hc.measurable
  have hVi : Integrable V (volume.prod μ) := by
    refine (integrable_prod_iff' hV.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · refine ae_of_all _ fun ξ => ?_
      change Integrable (fun w => W (w - (2 * Real.pi)⁻¹ • ξ)) volume
      simp only [sub_eq_add_neg]
      exact (measurePreserving_add_right volume (-((2 * Real.pi)⁻¹ • ξ))).integrable_comp_of_integrable hW
    · have he (ξ : Space d) : (∫ w, ‖V (w, ξ)‖) = ∫ w, ‖W w‖ := by
        change (∫ w, ‖W (w - (2 * Real.pi)⁻¹ • ξ)‖) = _
        simpa only [sub_eq_add_neg] using integral_add_right_eq_self (fun w => ‖W w‖)
          (-((2 * Real.pi)⁻¹ • ξ))
      simp_rw [he]
      exact integrable_const _
  refine hVi.mono (((measurable_complexGradientSymbol_entry i j).comp measurable_fst).mul
    (Complex.continuous_ofReal.measurable.comp hV)).aestronglyMeasurable ?_
  exact ae_of_all _ fun z => by
    change ‖(euclideanGradientSymbol z.1 i j : ℂ) * (V z : ℂ)‖ ≤ ‖V z‖
    rw [norm_mul, Complex.norm_real (V z)]
    exact mul_le_of_le_one_left (norm_nonneg (V z)) (norm_complexGradientSymbol_entry_le i j _)

variable (U : Space d → H ≃ₗᵢ[ℂ] H)
  (hzero : ∀ f, U 0 f = f) (hadd : ∀ x y f, U (x + y) f = U x (U y f))
  (hcont : ∀ f, Continuous fun x => U x f)

private theorem diagonalPairing (R : ℝ) (hR : R ≠ 0) (i j : Fin d) (f : H) :
    inner ℂ (orbit U hcont hR f) (rieszSpatialGradientEntry i j (orbit U hcont hR f)) =
      (volume (cube d R)).toReal • inner ℂ f
        (unitaryBoundedMultiplier U hzero hadd hcont (cubeSymbol i j R)
          (measurable_cubeSymbol i j R) (norm_cubeSymbol_le i j R) f) := by
  let μ : Measure (Space d) := unitaryCoefficientMeasure U hzero hadd f (hcont f)
  let χ := (cube d R).indicator (fun _ => (1 : ℂ))
  have h₁ : Integrable χ := memLp_one_iff_integrable.mp
    (memLp_indicator_const 1 (cubeMeas d R) _ (Or.inr (cubeFin d hR)))
  have h₂ : MemLp χ 2 volume := memLp_indicator_const 2 (cubeMeas d R) _ (Or.inr (cubeFin d hR))
  let W := orbit U hcont hR f
  let b := fun w : Space d => (euclideanGradientSymbol w i j : ℂ)
  have h : MemLp (cubeSymbol i j R) 2 μ := MemLp.of_bound
    (measurable_cubeSymbol i j R).aestronglyMeasurable 1 (ae_of_all _ (norm_cubeSymbol_le i j R))
  rw [unitaryBoundedMultiplier_apply U hzero hadd hcont _ _ _ f h, inner_unitarySpectralApply]
  rw [← (Lp.fourierTransformₗᵢ (Space d) H).inner_map_map W (rieszSpatialGradientEntry i j W),
    L2.inner_def]
  have he : (∫ w, inner ℂ ((𝓕 W : Lp H 2 volume) w)
      ((𝓕 (rieszSpatialGradientEntry i j W) : Lp H 2 volume) w)) =
      ∫ w, ∫ ξ, b w * (‖𝓕 χ (w - (2 * Real.pi)⁻¹ • ξ)‖ ^ 2 : ℝ) ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_fourier_rieszWindowedOrbit U hcont χ h₁ h₂ f,
      ae_fourier_rieszSpatialMultiplier (measurable_complexGradientSymbol_entry i j)
        (norm_complexGradientSymbol_entry_le i j) W] with w hw hb
    rw [rieszSpatialGradientEntry, hb]
    change (𝓕 W : Lp H 2 volume) w = _ at hw
    rw [hw, inner_smul_right, inner_self_eq_norm_sq_to_K]
    obtain ⟨hk, hspec⟩ := fourier_rieszWindowedOrbit_integral U hzero hadd hcont χ h₁ f w
    rw [hspec]
    let m := fun ξ => 𝓕 χ (w - (2 * Real.pi)⁻¹ • ξ)
    have hn : (↑‖unitarySpectralApply U hzero hadd hcont f m hk‖ : ℂ) ^ 2 =
        (∫ ξ, ‖m ξ‖ ^ 2 ∂μ : ℝ) := by
      exact (Complex.ofReal_pow _ 2).symm.trans
        (congrArg Complex.ofReal (norm_sq_unitarySpectralApply U hzero hadd hcont f m hk))
    change b w * ((↑‖unitarySpectralApply U hzero hadd hcont f m hk‖ : ℂ) ^ 2) = _
    rw [hn, ← integral_complex_ofReal, integral_const_mul]

  change (∫ w, inner ℂ ((𝓕 W : Lp H 2 volume) w) ((𝓕 (rieszSpatialGradientEntry i j W) : Lp H 2 volume) w)) =
    (volume (cube d R)).toReal • ∫ ξ, cubeSymbol i j R ξ ∂μ
  rw [he, integral_integral_swap (integrable_cubePairIntegrand R hR i j μ)]
  change (∫ ξ, (∫ w, (euclideanGradientSymbol w i j : ℂ) *
    (‖𝓕 ((cube d R).indicator (fun _ => (1 : ℂ))) (w - (2 * Real.pi)⁻¹ • ξ)‖ ^ 2 : ℝ)) ∂μ) = _
  simp_rw [cubeSymbol_eq i j R hR, integral_const_mul, Complex.real_smul]

/-- Plancherel gives the bilinear pairing with the averaged matrix entry. -/
theorem entryPairing (R : ℝ) (hR : R ≠ 0) (i j : Fin d) (f g : H) :
    (volume (cube d R)).toReal⁻¹ •
      inner ℂ (orbit U hcont hR g) (rieszSpatialGradientEntry i j (orbit U hcont hR f)) =
      inner ℂ g (unitaryBoundedMultiplier U hzero hadd hcont (cubeSymbol i j R)
        (measurable_cubeSymbol i j R) (norm_cubeSymbol_le i j R) f) := by
  let W := orbitLinear U hcont hR
  let V := (volume (cube d R)).toReal
  let S := (W.adjoint.comp (rieszSpatialGradientEntry i j)).comp W
  let M := unitaryBoundedMultiplier U hzero hadd hcont (cubeSymbol i j R)
    (measurable_cubeSymbol i j R) (norm_cubeSymbol_le i j R)
  have hW (x : H) : W x = orbit U hcont hR x := by
    unfold W orbitLinear
    rfl
  have he : (S : H →ₗ[ℂ] H) = ((V • M : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
    apply (ext_inner_map _ _).mp
    intro x
    have hd : inner ℂ x (S x) = inner ℂ x (V • M x) := by
      change inner ℂ x (W.adjoint (rieszSpatialGradientEntry i j (W x))) = inner ℂ x (V • M x)
      rw [ContinuousLinearMap.adjoint_inner_right, inner_smul_right_eq_smul, hW]
      exact diagonalPairing U hzero hadd hcont R hR i j x
    have hh := congrArg (starRingEnd ℂ) hd
    rw [inner_conj_symm, inner_conj_symm] at hh
    exact hh
  have hx := congrArg (fun L : H →ₗ[ℂ] H => L f) he
  change W.adjoint (rieszSpatialGradientEntry i j (W f)) = V • M f at hx
  have hv : V ≠ 0 := (ENNReal.toReal_pos (cubePos d hR).ne' (cubeFin d hR)).ne'
  rw [← hW g, ← hW f]
  change V⁻¹ • inner ℂ (W g) (rieszSpatialGradientEntry i j (W f)) = inner ℂ g (M f)
  rw [← ContinuousLinearMap.adjoint_inner_right, hx, inner_smul_right_eq_smul, smul_smul,
    inv_mul_cancel₀ hv, one_smul]

/-- The density of the cross spectral pairing with respect to the input's
diagonal spectral measure, in its cyclic representation. -/
noncomputable def spectralDensity (f g : H) :
    Lp ℂ 2 (unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure (Space d)) :=
  (unitaryCyclicIsometry U hzero hadd f (hcont f)).toContinuousLinearMap.adjoint g

theorem spectralPairing (f g : H) (b : Space d → ℂ) (hb : Measurable b) {B : ℝ}
    (hB : ∀ ξ, ‖b ξ‖ ≤ B) :
    inner ℂ g (unitaryBoundedMultiplier U hzero hadd hcont b hb hB f) =
      ∫ ξ, star (spectralDensity U hzero hadd hcont f g ξ) * b ξ
        ∂(unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure (Space d)) := by
  let μ : Measure (Space d) := unitaryCoefficientMeasure U hzero hadd f (hcont f)
  have hm : MemLp b 2 μ := MemLp.of_bound hb.aestronglyMeasurable B (ae_of_all _ hB)
  rw [unitaryBoundedMultiplier_apply U hzero hadd hcont b hb hB f hm]
  change inner ℂ g ((unitaryCyclicIsometry U hzero hadd f (hcont f)).toContinuousLinearMap (hm.toLp b)) = _
  rw [← ContinuousLinearMap.adjoint_inner_left, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp] with ξ hξ
  rw [hξ, RCLike.inner_apply']
  rfl

/-- On a Borel set the density integrates to the matrix element of the
spectral projection. -/
theorem spectralDensity_integral (f g : H) (s : Set (Space d)) (hs : MeasurableSet s) :
    (∫ ξ in s, star (spectralDensity U hzero hadd hcont f g ξ)
      ∂(unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure (Space d))) =
      inner ℂ g (unitarySpectralProjection U hzero hadd hcont s hs f) := by
  let μ : Measure (Space d) := unitaryCoefficientMeasure U hzero hadd f (hcont f)
  let J := (unitaryCyclicIsometry U hzero hadd f (hcont f)).toContinuousLinearMap
  rw [unitarySpectralProjection_apply]
  change _ = inner ℂ g (J (indicatorConstLp 2 hs (measure_ne_top μ _) 1))
  rw [← ContinuousLinearMap.adjoint_inner_left, L2.inner_def, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [indicatorConstLp_coeFn (μ := μ) (p := 2) (hs := hs)
    (hμs := measure_ne_top μ _) (c := (1 : ℂ))] with ξ hξ
  rw [hξ, RCLike.inner_apply']
  by_cases h : ξ ∈ s <;> simp [h, J, spectralDensity]

/-- Dominated convergence for the cross spectral pairing. The density is
integrable because the diagonal coefficient measure is finite. -/
private theorem spectralPairingLimit (i j : Fin d) (f g : H)
    (hf : (unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure (Space d)) {0} = 0)
    (R : ℕ → ℝ) (ht : Tendsto R atTop atTop) :
    Tendsto (fun k => ∫ ξ, star (spectralDensity U hzero hadd hcont f g ξ) * cubeSymbol i j (R k) ξ
        ∂(unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure (Space d)))
      atTop (𝓝 (inner ℂ g (unitaryBoundedMultiplier U hzero hadd hcont
        (fun ξ => (euclideanGradientSymbol ξ i j : ℂ))
        (measurable_complexGradientSymbol_entry i j) (norm_complexGradientSymbol_entry_le i j) f))) := by
  rw [spectralPairing U hzero hadd hcont]
  let μ : Measure (Space d) := unitaryCoefficientMeasure U hzero hadd f (hcont f)
  let a := spectralDensity U hzero hadd hcont f g
  have ha : Integrable (⇑a) μ := (Lp.memLp a).integrable (by norm_num)
  apply tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖a ξ‖)
  · exact .of_forall fun k => (ha.aestronglyMeasurable.star.mul
      (measurable_cubeSymbol i j (R k)).aestronglyMeasurable)
  · exact .of_forall fun k => ae_of_all _ fun ξ => by
      rw [norm_mul, norm_star]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_cubeSymbol_le i j (R k) ξ)
  · exact ha.norm
  · have hz : ∀ᵐ ξ ∂μ, ξ ≠ 0 := by
      rw [ae_iff]
      change μ {ξ | ¬ ξ ≠ 0} = 0
      simpa only [not_not] using (show μ {ξ | ξ = 0} = 0 from hf)
    filter_upwards [hz] with ξ hξ
    exact ((tendsto_cubeSymbol i j hξ).comp ht).const_mul (star (a ξ))

/-- The expected Euclidean pairing per unit volume is the sum of the
convolved symbol entries integrated against their cross spectral pairings. -/
theorem pairingIdentity (hP : ShellLaw d gamma cstar P)
    (F G : Lp (HilbertVec d) 2 P.toMeasure) {R : ℝ} (hR : R ≠ 0) :
    let U := shellEuclideanTranslation hP
    let hzero := shellEuclideanTranslation_zero hP
    let hadd := shellEuclideanTranslation_add hP
    let hcont := continuous_shellEuclideanTranslation hP
    pairing hP hR F G =
      (∑ i : Fin d, ∑ j : Fin d, ∫ ξ,
        star (spectralDensity U hzero hadd hcont (rieszComplexCoordinate j F)
          (rieszComplexCoordinate i G) ξ) * cubeSymbol i j R ξ
          ∂(shellSpectralMeasure hP (rieszComplexCoordinate j F) : Measure (Space d))).re := by
  dsimp only [pairing]
  let V := (volume (cube d R)).toReal
  rw [div_eq_mul_inv, mul_comm]
  rw [← show ∀ z : ℂ, (V⁻¹ • z).re = V⁻¹ * z.re from
    fun z => Complex.reCLM.map_smul _ z]
  simp only [inner_sum, Finset.smul_sum]
  apply congrArg Complex.re
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [V]
  rw [entryPairing (shellEuclideanTranslation hP) (shellEuclideanTranslation_zero hP)
    (shellEuclideanTranslation_add hP) (continuous_shellEuclideanTranslation hP) R hR i j,
    spectralPairing]
  rfl

private theorem spectralEntry_im (hP : ShellLaw d gamma cstar P)
    (F G : Lp (HilbertVec d) 2 P.toMeasure) (i j : Fin d) (R : ℝ) :
    (∫ ξ, star (spectralDensity (shellEuclideanTranslation hP)
        (shellEuclideanTranslation_zero hP) (shellEuclideanTranslation_add hP)
        (continuous_shellEuclideanTranslation hP) (rieszComplexCoordinate j F)
        (rieszComplexCoordinate i G) ξ) * cubeSymbol i j R ξ
        ∂(shellSpectralMeasure hP (rieszComplexCoordinate j F) : Measure (Space d))).im = 0 := by
  let f := rieszComplexCoordinate j F
  let g := rieszComplexCoordinate i G
  let μ : Measure (Space d) := shellSpectralMeasure hP f
  have hm : MemLp (cubeSymbol i j R) 2 μ := MemLp.of_bound
    (measurable_cubeSymbol i j R).aestronglyMeasurable 1 (ae_of_all _ (norm_cubeSymbol_le i j R))
  change (∫ ξ, star (spectralDensity (shellEuclideanTranslation hP)
    (shellEuclideanTranslation_zero hP) (shellEuclideanTranslation_add hP)
    (continuous_shellEuclideanTranslation hP) f g ξ) * cubeSymbol i j R ξ ∂μ).im = 0
  dsimp only [μ, shellSpectralMeasure]
  rw [← spectralPairing (shellEuclideanTranslation hP) (shellEuclideanTranslation_zero hP)
    (shellEuclideanTranslation_add hP) (continuous_shellEuclideanTranslation hP)
    f g _ (measurable_cubeSymbol i j R) (norm_cubeSymbol_le i j R),
    unitaryBoundedMultiplier_apply _ _ _ _ _ _ _ _ hm]
  let v := shellSpectralApply hP f (cubeSymbol i j R) hm
  have hv : shellLpConjugation P.toMeasure v = v :=
    shellSpectralApply_real hP f (shellLpConjugation_rieszComplexCoordinate j F) _ hm
      (cubeSymbol_conj_neg i j R)
  have hc := inner_shellLpConjugation P.toMeasure g v
  rw [show shellLpConjugation P.toMeasure g = g from shellLpConjugation_rieszComplexCoordinate i G,
    hv] at hc
  have hi := congrArg Complex.im hc
  rw [Complex.conj_im] at hi
  change (inner ℂ g v).im = 0
  linarith

/-- Lemma 4.4(iii): the expected spatial pairing of bounded realizations,
divided by R to the dimension, is the sum of the spectral pairings of
the entries of the window-averaged symbol. -/
theorem samplePairingIdentity (hd : 2 ≤ d) (hP : ShellLaw d gamma cstar P)
    (F G : Lp (HilbertVec d) 2 P.toMeasure) {R : ℝ} (hR : 0 < R)
    {f g : ShellSequence d → HilbertVec d} (hf : Measurable f) (hg : Measurable g)
    (hF : (⇑F) =ᵐ[P.toMeasure] f) (hG : (⇑G) =ᵐ[P.toMeasure] g)
    {A B : ℝ} (hA : ∀ ω, ‖f ω‖ ≤ A) (hB : ∀ ω, ‖g ω‖ ≤ B) :
    let U := shellEuclideanTranslation hP
    let hzero := shellEuclideanTranslation_zero hP
    let hadd := shellEuclideanTranslation_add hP
    let hcont := continuous_shellEuclideanTranslation hP
    let hs := cubeMeas d R
    let ht := cubeFin d hR.ne'
    (((∫ ω, inner ℝ (rieszWindowedSampleL2 hs ht hg hB ω)
      (euclideanGradientProjection d (rieszWindowedSampleL2 hs ht hf hA ω)) ∂P.toMeasure) / R ^ d : ℝ) : ℂ) =
      ∑ i : Fin d, ∑ j : Fin d, ∫ ξ,
        star (spectralDensity U hzero hadd hcont (rieszComplexCoordinate j F)
          (rieszComplexCoordinate i G) ξ) * cubeSymbol i j R ξ
          ∂(shellSpectralMeasure hP (rieszComplexCoordinate j F) : Measure (Space d)) := by
  dsimp only
  apply Complex.ext
  · rw [Complex.ofReal_re, ← pairingIdentity hP F G hR.ne', pairing,
      cubeSamples hd hP hR.ne' F G hf hg hF hG hA hB, cubeVolume d hR]
  · simp only [Complex.ofReal_im, Complex.im_sum, spectralEntry_im hP F G, Finset.sum_const_zero]

/-- The normalized pairing converges for a centered input and any square-integrable test. -/
theorem pairingLimit (hP : ShellLaw d gamma cstar P)
    (F G : Lp (HilbertVec d) 2 P.toMeasure) (hf : ∫ ω, F ω ∂P.toMeasure = 0)
    (R : ℕ → ℝ) (hR : ∀ k, R k ≠ 0) (ht : Tendsto R atTop atTop) :
    Tendsto (fun k => pairing hP (hR k) F G) atTop
      (𝓝 (inner ℝ G (rieszStationaryMultiplier hP F))) := by
  have hz (j : Fin d) : ∫ ω, rieszComplexCoordinate j F ω ∂P.toMeasure = 0 := by
    rw [integral_rieszComplexCoordinate, hf]
    simp
  have h := tendsto_finsetSum (s := Finset.univ) fun i _ =>
    tendsto_finsetSum (s := Finset.univ) fun j _ =>
      spectralPairingLimit (shellEuclideanTranslation hP) (shellEuclideanTranslation_zero hP)
        (shellEuclideanTranslation_add hP) (continuous_shellEuclideanTranslation hP)
        i j (rieszComplexCoordinate j F) (rieszComplexCoordinate i G)
        (shellSpectralMeasure_zero_of_mean_zero hP _ (hz j)) R ht
  simp only [← inner_sum] at h
  rw [rieszStationaryMultiplier, inner_rieszRealVector]
  simp only [shellGradientMultiplier, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, LinearMap.proj_apply]
  refine (Complex.continuous_re.continuousAt.tendsto.comp h).congr' (.of_forall fun k => ?_)
  exact (pairingIdentity hP F G (hR k)).symm

end SpontaneousStochasticity.Deductions.Riesz
