module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The integrated fractional Fourier weight

The near/far radial estimate is adapted to the Euclidean norm from the
supremum-norm majorant in the source below. The oscillatory factor is kept
in the change of variables, so integration gives an exact radial identity.

Ported from nitromannitol/subdiffusive-process@4c6b8fa60357a07fd5713e5104a6cc70f8e432dc:
SubdiffusiveProcess/CoarseGrainingVocab/Section8Resolvent/FluxRowFractionalRadial.lean
-/

public section

namespace SpontaneousStochasticity.Fractional

open MeasureTheory
open scoped ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The nonnegative Fourier weight in the squared fractional difference integral. -/
@[expose] noncomputable def fractionalFourierKernel (s : ℝ) (ξ h : E) : ℝ≥0∞ :=
  ENNReal.ofReal
    (‖(Real.fourierChar (inner ℝ ξ h) : ℂ) - 1‖ ^ 2 /
      ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem measurable_fractionalFourierKernel [SecondCountableTopology E] (s : ℝ) :
    Measurable (fun z : E × E => fractionalFourierKernel s z.1 z.2) := by
  have hn : Continuous (fun z : E × E =>
      ‖Complex.exp (↑(2 * Real.pi * inner ℝ z.1 z.2) * Complex.I) - 1‖ ^ (2 : ℕ)) := by
    fun_prop
  unfold fractionalFourierKernel
  simp only [Real.fourierChar_apply]
  exact (hn.measurable.div (measurable_snd.norm.pow_const _)).ennreal_ofReal

omit [FiniteDimensional ℝ E] in
theorem measurable_fractionalFourierKernel_right (s : ℝ) (ξ : E) :
    Measurable (fractionalFourierKernel s ξ) := by
  have hn : Continuous (fun h : E =>
      ‖Complex.exp (↑(2 * Real.pi * inner ℝ ξ h) * Complex.I) - 1‖ ^ (2 : ℕ)) := by
    fun_prop
  unfold fractionalFourierKernel
  simp only [Real.fourierChar_apply]
  exact (hn.measurable.div (continuous_norm.measurable.pow_const _)).ennreal_ofReal

private theorem integrable_radial_majorant [Nontrivial E] {s : ℝ}
    (hs : 0 < s) (hs' : s < 1) :
    Integrable (fun h : E => min 4 ((2 * Real.pi) ^ 2 * ‖h‖ ^ 2) /
      ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) volume := by
  let d := Module.finrank ℝ E
  let a := (2 * Real.pi) ^ 2
  let F : ℝ → ℝ := fun r => min 4 (a * r ^ 2) / r ^ ((d : ℝ) + 2 * s)
  change Integrable (fun h : E => F ‖h‖) volume
  apply (integrable_fun_norm_addHaar volume).2
  have hd : 1 ≤ d := Module.finrank_pos
  have hmeas : Measurable (fun r : ℝ => r ^ (d - 1) • F r) := by
    unfold F
    fun_prop
  have hshape {r : ℝ} (hr : 0 < r) :
      r ^ (d - 1) • F r = min 4 (a * r ^ 2) * r ^ (-1 - 2 * s) := by
    rw [smul_eq_mul, ← Real.rpow_natCast, Nat.cast_sub hd, Nat.cast_one]
    have hp : r ^ (-1 - 2 * s) = r ^ ((d : ℝ) - 1) / r ^ ((d : ℝ) + 2 * s) := by
      rw [show (-1 - 2 * s : ℝ) = ((d : ℝ) - 1) - ((d : ℝ) + 2 * s) by ring,
        Real.rpow_sub hr]
    rw [hp]
    unfold F
    ring
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioo 0 1 ∪ Set.Ici 1 := by
    ext r
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
    constructor
    · intro hr
      exact (lt_or_ge r 1).imp (fun h => ⟨hr, h⟩) id
    · rintro (⟨hr, _⟩ | hr)
      · exact hr
      · exact zero_lt_one.trans_le hr
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hnear : IntegrableOn (fun r : ℝ => a * r ^ (1 - 2 * s)) (Set.Ioo 0 1) volume :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := 1 - 2 * s)
        (t := 1) one_pos).2 (by linarith)).const_mul a
    refine Integrable.mono' hnear hmeas.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr0 : 0 < r := hr.1
    rw [hshape hr0, Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ (a * r ^ 2) * r ^ (-1 - 2 * s) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = a * r ^ (1 - 2 * s) := by
        rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hr.1]
        congr 2
        push_cast
        ring
  · have hfar : IntegrableOn (fun r : ℝ => 4 * r ^ (-1 - 2 * s)) (Set.Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul 4
    refine Integrable.mono' (hfar.congr_set_ae Ioi_ae_eq_Ici.symm)
      hmeas.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
    have hr' : 0 < r := zero_lt_one.trans_le hr
    rw [hshape hr', Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem fractionalFourierKernel_le_majorant {ξ : E} (hξ : ‖ξ‖ = 1) (s : ℝ) (h : E) :
    fractionalFourierKernel s ξ h ≤ ENNReal.ofReal
      (min 4 ((2 * Real.pi) ^ 2 * ‖h‖ ^ 2) / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) := by
  let z : ℂ := Real.fourierChar (inner ℝ ξ h)
  have hz : ‖z‖ = 1 := Circle.norm_coe _
  have hfar : ‖z - 1‖ ≤ 2 := (norm_sub_le _ _).trans_eq (by rw [hz, norm_one]; norm_num)
  have hnear : ‖z - 1‖ ≤ (2 * Real.pi) * ‖h‖ := by
    unfold z
    rw [Real.fourierChar_apply, mul_comm _ Complex.I]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [hξ, one_mul] using abs_real_inner_le_norm ξ h
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact le_min ((pow_le_pow_left₀ (norm_nonneg _) hfar 2).trans_eq (by norm_num))
    ((pow_le_pow_left₀ (norm_nonneg _) hnear 2).trans_eq (mul_pow _ _ _))

private theorem lintegral_fractionalFourierKernel_ne_top [Nontrivial E] {s : ℝ} (hs : 0 < s)
    (hs' : s < 1) {ξ : E} (hξ : ‖ξ‖ = 1) :
    (∫⁻ h : E, fractionalFourierKernel s ξ h ∂volume) ≠ ⊤ := by
  let F : E → ℝ := fun h => min 4 ((2 * Real.pi) ^ 2 * ‖h‖ ^ 2) /
    ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)
  refine ne_top_of_le_ne_top (integrable_radial_majorant (E := E) hs hs').hasFiniteIntegral.ne ?_
  apply lintegral_mono
  intro h
  calc
    _ ≤ ENNReal.ofReal (F h) := fractionalFourierKernel_le_majorant hξ s h
    _ = ‖F h‖ₑ := by rw [← ofReal_norm, Real.norm_of_nonneg (by dsimp [F]; positivity)]

private theorem lintegral_fractionalFourierKernel_pos (s : ℝ) {ξ : E} (hξ : ‖ξ‖ = 1) :
    0 < ∫⁻ h : E, fractionalFourierKernel s ξ h ∂volume := by
  rw [lintegral_pos_iff_support (measurable_fractionalFourierKernel_right s ξ)]
  let A : Set E := {h | 0 < ‖(Real.fourierChar (inner ℝ ξ h) : ℂ) - 1‖}
  have hA : IsOpen A := by
    apply isOpen_lt continuous_const
    simp only [Real.fourierChar_apply]
    fun_prop
  have hmem : (1 / 2 : ℝ) • ξ ∈ A := by
    have hip : inner ℝ ξ ((1 / 2 : ℝ) • ξ) = 1 / 2 := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hξ]
      norm_num
    dsimp [A]
    rw [hip, Real.fourierChar_apply, show 2 * Real.pi * (1 / 2) = Real.pi by ring,
      Complex.exp_pi_mul_I]
    exact norm_pos_iff.mpr (by norm_num)
  refine (hA.measure_pos volume ⟨_, hmem⟩).trans_le (measure_mono ?_)
  intro h hh
  have hh' : h ≠ 0 := by
    intro heq
    subst h
    simp [A] at hh
  exact ne_of_gt (ENNReal.ofReal_pos.mpr
    (div_pos (pow_pos hh _) (Real.rpow_pos_of_pos (norm_pos_iff.mpr hh') _)))

private theorem lintegral_fractionalFourierKernel_isometry (s : ℝ) (U : E ≃ₗᵢ[ℝ] E)
    (ξ : E) :
    (∫⁻ h : E, fractionalFourierKernel s (U ξ) h ∂volume) =
      ∫⁻ h : E, fractionalFourierKernel s ξ h ∂volume := by
  rw [← U.measurePreserving.lintegral_comp_emb U.toHomeomorph.measurableEmbedding
    (fractionalFourierKernel s (U ξ))]
  apply lintegral_congr
  intro h
  simp only [fractionalFourierKernel, U.inner_map_map, U.norm_map]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem fractionalFourierKernel_scale (s : ℝ) {t : ℝ} (ht : 0 < t) (ξ h : E) :
    fractionalFourierKernel s (t • ξ) h =
      ENNReal.ofReal (t ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) *
        fractionalFourierKernel s ξ (t • h) := by
  rw [fractionalFourierKernel, fractionalFourierKernel, real_inner_smul_left, real_inner_smul_right,
    norm_smul, Real.norm_of_nonneg ht.le, Real.mul_rpow ht.le (norm_nonneg h),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), mul_div_assoc', mul_div_mul_left _ _
      (Real.rpow_pos_of_pos ht _).ne']

private theorem lintegral_fractionalFourierKernel_scale (s : ℝ) {t : ℝ} (ht : 0 < t) (ξ : E) :
    (∫⁻ h : E, fractionalFourierKernel s (t • ξ) h ∂volume) =
      ENNReal.ofReal (t ^ (2 * s)) * ∫⁻ h : E, fractionalFourierKernel s ξ h ∂volume := by
  let d := Module.finrank ℝ E
  have hlast : t ^ ((d : ℝ) + 2 * s) * |(t ^ d)⁻¹| = t ^ (2 * s) := by
    rw [abs_of_nonneg (by positivity : 0 ≤ (t ^ d)⁻¹), Real.rpow_add ht, Real.rpow_natCast]
    field_simp
  calc
    _ = ∫⁻ h : E, ENNReal.ofReal (t ^ ((d : ℝ) + 2 * s)) *
        fractionalFourierKernel s ξ (t • h) ∂volume :=
      lintegral_congr (fractionalFourierKernel_scale s ht ξ)
    _ = ENNReal.ofReal (t ^ ((d : ℝ) + 2 * s)) *
        ∫⁻ h : E, fractionalFourierKernel s ξ h ∂(Measure.map (fun x : E => t • x) volume) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_map (measurable_fractionalFourierKernel_right s ξ) (measurable_const_smul t)]
    _ = _ := by
      rw [Measure.map_addHaar_smul volume ht.ne', lintegral_smul_measure, smul_eq_mul,
        ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      change ENNReal.ofReal (t ^ ((d : ℝ) + 2 * s) * |(t ^ d)⁻¹|) * _ = _
      rw [hlast]

/-- The integrated oscillatory weight is a finite positive constant times
the homogeneous Fourier weight. The identity also holds in dimension zero. -/
theorem exists_fractional_fourier_weight {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧ ∀ ξ : E,
      (∫⁻ h : E, fractionalFourierKernel s ξ h ∂volume) =
        c * ENNReal.ofReal (‖ξ‖ ^ (2 * s)) := by
  have hzero : (∫⁻ h : E, fractionalFourierKernel s 0 h ∂volume) = 0 := by
    simp [fractionalFourierKernel]
  have hrzero : ENNReal.ofReal ((0 : ℝ) ^ (2 * s)) = 0 := by
    rw [Real.zero_rpow (by positivity : 0 < 2 * s).ne', ENNReal.ofReal_zero]
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine ⟨1, by simp, by simp, fun ξ => ?_⟩
    rw [Subsingleton.elim ξ (0 : E), hzero, norm_zero, hrzero, mul_zero]
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  let e := ‖w‖⁻¹ • w
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  refine ⟨_, lintegral_fractionalFourierKernel_pos s he,
    (lintegral_fractionalFourierKernel_ne_top hs hs' he).lt_top, fun ξ => ?_⟩
  by_cases hξ : ξ = 0
  · rw [hξ, hzero, norm_zero, hrzero, mul_zero]
  let η := ‖ξ‖⁻¹ • ξ
  have ht := norm_pos_iff.mpr hξ
  have hη : ‖η‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ ht.ne']
  let U := (ℝ ∙ (e - η))ᗮ.reflection
  have hU : U e = η := Submodule.reflection_sub (he.trans hη.symm)
  have hscale : ‖ξ‖ • η = ξ := by
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  conv_lhs => rw [← hscale, lintegral_fractionalFourierKernel_scale s ht, ← hU,
    lintegral_fractionalFourierKernel_isometry]
  exact mul_comm _ _

end SpontaneousStochasticity.Fractional
