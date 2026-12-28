module

public import SpontaneousStochasticity.Riesz.SpatialGradientEntry
import all SpontaneousStochasticity.Riesz.UnitCube
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import SpontaneousStochasticity.Riesz.MatrixMultiplier
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Fourier concentration on dilates of the unit cube in Lemma 4.4 -/

public section

namespace SpontaneousStochasticity.Deductions.Riesz

open SpontaneousStochasticity.Riesz MeasureTheory Homogenization EuclideanProjection
open TranslationSpectral Filter
open scoped ENNReal Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open scoped FourierTransform RealInnerProductSpace ComplexConjugate

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The localization cube of side R. -/
@[expose] noncomputable def cube (d : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  (fun x => R⁻¹ • x) ⁻¹' rieszUnitCube d

theorem cubeMeas (d : ℕ) (R : ℝ) : MeasurableSet (cube d R) :=
  ((measurable_const (a := R⁻¹)).smul (measurable_id (α := Space d))) (measurableSet_rieszUnitCube d)

private theorem cubeVol (d : ℕ) {R : ℝ} (hR : R ≠ 0) :
    volume (cube d R) = ENNReal.ofReal |((R⁻¹) ^ Module.finrank ℝ (Space d))⁻¹| := by
  rw [cube, ← Measure.map_apply (show Measurable (fun x : Space d => R⁻¹ • x) by fun_prop)
    (measurableSet_rieszUnitCube d), Measure.map_addHaar_smul volume (inv_ne_zero hR),
    Measure.smul_apply, volume_rieszUnitCube, smul_eq_mul, mul_one]

/-- The volume of a cube of positive side length R is R to the dimension. -/
theorem cubeVolume (d : ℕ) {R : ℝ} (hR : 0 < R) :
    (volume (cube d R)).toReal = R ^ d := by
  rw [cubeVol d hR.ne', ENNReal.toReal_ofReal (abs_nonneg _), finrank_euclideanSpace_fin,
    inv_pow, inv_inv, abs_of_nonneg (pow_nonneg hR.le _)]

theorem cubePos (d : ℕ) {R : ℝ} (hR : R ≠ 0) : 0 < volume (cube d R) := by
  rw [cubeVol d hR]
  exact ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero (pow_ne_zero _ (inv_ne_zero hR))))

theorem cubeFin (d : ℕ) {R : ℝ} (hR : R ≠ 0) : volume (cube d R) ≠ ∞ := by
  rw [cubeVol d hR]
  exact ENNReal.ofReal_ne_top

private theorem scaleIntegral {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (R : ℝ) (hR : R ≠ 0) (g : Space d → H) :
    (∫ x, g (R⁻¹ • x)) = (volume (cube d R)).toReal • ∫ x, g x := by
  rw [Measure.integral_comp_smul, cubeVol d hR, ENNReal.toReal_ofReal (abs_nonneg _)]

private theorem cubeFourier (R : ℝ) (hR : R ≠ 0) (w : Space d) :
    𝓕 ((cube d R).indicator (fun _ => (1 : ℂ))) w =
      (volume (cube d R)).toReal • 𝓕 ((rieszUnitCube d).indicator (fun _ => (1 : ℂ))) (R • w) := by
  rw [Real.fourier_eq, Real.fourier_eq, ← scaleIntegral R hR]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [real_inner_smul_left, real_inner_smul_right, inv_mul_cancel_left₀ hR]
  rfl

/-- The window weight has integral one by Plancherel. -/
theorem cubeWeightIntegral : (∫ w, rieszUnitCubeWeight d w) = 1 := by
  let χ := (rieszUnitCube d).indicator (fun _ => (1 : ℂ))
  have hs := measurableSet_rieszUnitCube d
  have ht : volume (rieszUnitCube d) ≠ ∞ := by rw [volume_rieszUnitCube]; exact ENNReal.one_ne_top
  have h₁ : Integrable χ := memLp_one_iff_integrable.mp (memLp_indicator_const 1 hs _ (Or.inr ht))
  have h₂ : MemLp χ 2 volume := memLp_indicator_const 2 hs _ (Or.inr ht)
  let F := h₂.toLp χ
  calc
    _ = ‖(𝓕 F : Lp ℂ 2 volume)‖ ^ 2 := by
      rw [norm_sq_rieszSpatialL2]
      apply integral_congr_ae
      filter_upwards [ae_fourier_memLp_two_of_integrable h₁ h₂] with w hw
      rw [hw]
      rfl
    _ = ‖F‖ ^ 2 := by rw [Lp.norm_fourier_eq]
    _ = 1 := by
      rw [norm_sq_rieszSpatialL2]
      calc
        _ = ∫ w, (rieszUnitCube d).indicator (fun _ => (1 : ℝ)) w := by
          apply integral_congr_ae
          filter_upwards [h₂.coeFn_toLp] with w hw
          rw [hw]
          by_cases h : w ∈ rieszUnitCube d <;> simp [χ, h]
        _ = 1 := by rw [integral_indicator hs, setIntegral_const, measureReal_def,
          volume_rieszUnitCube]; simp

/-- The multiplier entry averaged against the rescaled window. Spatial Fourier
frequencies use the convention with a factor of two pi in the character. -/
@[expose] noncomputable def cubeSymbol (i j : Fin d) (R : ℝ) (ξ : Space d) : ℂ :=
  ∫ w, (euclideanGradientSymbol ((2 * Real.pi)⁻¹ • ξ + R⁻¹ • w) i j : ℂ) *
    (rieszUnitCubeWeight d w : ℂ)

theorem measurable_cubeSymbol (i j : Fin d) (R : ℝ) : Measurable (cubeSymbol i j R) := by
  have hg : Measurable (fun z : Space d × Space d => (2 * Real.pi)⁻¹ • z.1 + R⁻¹ • z.2) := by fun_prop
  exact (((measurable_complexGradientSymbol_entry i j).comp hg).mul
    (Complex.continuous_ofReal.measurable.comp ((measurable_rieszUnitCubeWeight d).comp measurable_snd))
      ).stronglyMeasurable.integral_prod_right'.measurable

private theorem cubeSymbolIntegrand_bound (i j : Fin d) (R : ℝ) (ξ w : Space d) :
    ‖(euclideanGradientSymbol ((2 * Real.pi)⁻¹ • ξ + R⁻¹ • w) i j : ℂ) *
        (rieszUnitCubeWeight d w : ℂ)‖ ≤ rieszUnitCubeWeight d w := by
  rw [norm_mul, Complex.norm_real (rieszUnitCubeWeight d w), Real.norm_of_nonneg (show 0 ≤ rieszUnitCubeWeight d w from sq_nonneg _)]
  exact mul_le_of_le_one_left (sq_nonneg _) (norm_complexGradientSymbol_entry_le i j _)

theorem norm_cubeSymbol_le (i j : Fin d) (R : ℝ) (ξ : Space d) :
    ‖cubeSymbol i j R ξ‖ ≤ 1 := by
  rw [cubeSymbol, ← cubeWeightIntegral (d := d)]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      (integrable_rieszUnitCubeWeight d) (ae_of_all _ (cubeSymbolIntegrand_bound i j R ξ)))

private theorem cubeWeight_neg (w : Space d) :
    rieszUnitCubeWeight d (-w) = rieszUnitCubeWeight d w := by
  let χ := (rieszUnitCube d).indicator (fun _ => (1 : ℂ))
  have he : χ ∘ (LinearIsometryEquiv.neg ℝ : Space d ≃ₗᵢ[ℝ] Space d) = χ := by
    funext x
    have hm : -x ∈ rieszUnitCube d ↔ x ∈ rieszUnitCube d := by
      unfold rieszUnitCube
      rw [Classical.openCube_eq_supBall _ zero_lt_one]
      simp [Metric.mem_ball, dist_zero_right]
    change χ (-x) = χ x
    by_cases h : x ∈ rieszUnitCube d
    · simp [χ, h, hm.mpr h]
    · have hn : -x ∉ rieszUnitCube d := fun hn => h (hm.mp hn)
      simp [χ, h, hn]
  have h := Real.fourier_comp_linearIsometry (LinearIsometryEquiv.neg ℝ) χ w
  rw [he] at h
  change 𝓕 χ w = 𝓕 χ (-w) at h
  change ‖𝓕 χ (-w)‖ ^ 2 = ‖𝓕 χ w‖ ^ 2
  rw [← h]

/-- Reflection of frequency conjugates the averaged symbol. -/
theorem cubeSymbol_conj_neg (i j : Fin d) (R : ℝ) (ξ : Space d) :
    cubeSymbol i j R (-ξ) = starRingEnd ℂ (cubeSymbol i j R ξ) := by
  unfold cubeSymbol
  rw [← integral_conj, ← integral_neg_eq_self]
  apply integral_congr_ae
  refine ae_of_all _ fun w => ?_
  simp only [smul_neg, ← neg_add, cubeWeight_neg, map_mul, Complex.conj_ofReal]
  have h (x : Space d) : euclideanGradientSymbol (-x) = euclideanGradientSymbol x := by
    simpa only [neg_smul, one_smul] using euclideanGradientSymbol_smul (-1) (by norm_num) x
  rw [h]

/-- The normalized Fourier convolution equals the rescaled cube symbol. -/
theorem cubeSymbol_eq (i j : Fin d) (R : ℝ) (hR : R ≠ 0) (ξ : Space d) :
    let V := (volume (cube d R)).toReal
    (∫ w, (euclideanGradientSymbol w i j : ℂ) *
      (‖𝓕 ((cube d R).indicator (fun _ => (1 : ℂ))) (w - (2 * Real.pi)⁻¹ • ξ)‖ ^ 2 : ℝ)) =
        (V : ℂ) * cubeSymbol i j R ξ := by
  dsimp only
  let V := (volume (cube d R)).toReal
  let u := (2 * Real.pi)⁻¹ • ξ
  let F (w : Space d) : ℂ := (euclideanGradientSymbol w i j : ℂ) *
    (‖𝓕 ((cube d R).indicator (fun _ => (1 : ℂ))) (w - u)‖ ^ 2 : ℝ)
  have hV : 0 < V := ENNReal.toReal_pos (cubePos d hR).ne' (cubeFin d hR)
  have ht : (∫ w, F (R⁻¹ • w + u)) = (V : ℂ) * ∫ w, F w := by
    rw [scaleIntegral R hR (fun w => F (w + u))]
    change V • (∫ w, F (w + u)) = _
    rw [integral_add_right_eq_self, Complex.real_smul]
  have hf (w : Space d) : F (R⁻¹ • w + u) =
      (V : ℂ) ^ 2 * ((euclideanGradientSymbol (u + R⁻¹ • w) i j : ℂ) *
        (rieszUnitCubeWeight d w : ℂ)) := by
    dsimp only [F]
    rw [add_sub_cancel_right, cubeFourier R hR, smul_inv_smul₀ hR,
      norm_smul, Real.norm_of_nonneg hV.le, add_comm (R⁻¹ • w) u]
    unfold rieszUnitCubeWeight
    push_cast
    ring
  simp_rw [hf, integral_const_mul] at ht
  exact (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hV.ne') (by rw [← ht, pow_two, mul_assoc]; rfl)).symm

/-- The approximate identity converges at each nonzero stationary frequency. -/
theorem tendsto_cubeSymbol (i j : Fin d) {ξ : Space d} (hξ : ξ ≠ 0) :
    Tendsto (fun R : ℝ => cubeSymbol i j R ξ) atTop
      (𝓝 (euclideanGradientSymbol ξ i j : ℂ)) := by
  let b := fun ξ : Space d => (euclideanGradientSymbol ξ i j : ℂ)
  have hc : ContinuousAt b ((2 * Real.pi)⁻¹ • ξ) := by
    unfold b euclideanGradientSymbol
    apply Complex.continuous_ofReal.continuousAt.comp
    exact ContinuousAt.div (by fun_prop) (by fun_prop)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (smul_ne_zero (by positivity) hξ)))
  have he : b ((2 * Real.pi)⁻¹ • ξ) = b ξ := by
    simp only [b, euclideanGradientSymbol_smul _ (by positivity : (2 * Real.pi)⁻¹ ≠ 0)]
  have ht := tendsto_integral_filter_of_dominated_convergence
    (fun w : Space d => rieszUnitCubeWeight d w)
    (F := fun (R : ℝ) w => b ((2 * Real.pi)⁻¹ • ξ + R⁻¹ • w) * (rieszUnitCubeWeight d w : ℂ))
    (f := fun w => b ξ * (rieszUnitCubeWeight d w : ℂ))
    (.of_forall fun R => (((measurable_complexGradientSymbol_entry i j).comp
      (show Measurable (fun w : Space d => (2 * Real.pi)⁻¹ • ξ + R⁻¹ • w) by fun_prop)).mul
      (Complex.continuous_ofReal.measurable.comp (measurable_rieszUnitCubeWeight d))).aestronglyMeasurable)
    (.of_forall fun R => ae_of_all _ (cubeSymbolIntegrand_bound i j R ξ))
    (integrable_rieszUnitCubeWeight d)
    (ae_of_all _ fun w => by
      have h := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const w).const_add ((2 * Real.pi)⁻¹ • ξ)
      rw [zero_smul, add_zero] at h
      simpa only [Function.comp_apply, he] using (hc.tendsto.comp h).mul_const (rieszUnitCubeWeight d w : ℂ))
  rw [integral_const_mul, integral_complex_ofReal, cubeWeightIntegral, Complex.ofReal_one, mul_one] at ht
  exact ht

end SpontaneousStochasticity.Deductions.Riesz
