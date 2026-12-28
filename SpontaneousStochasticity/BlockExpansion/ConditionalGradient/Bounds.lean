module

public import SpontaneousStochasticity.BlockExpansion.ConditionalGradient.Average
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Shell.Actions
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Moment inequalities for extended nonnegative sizes -/

@[expose] public section
noncomputable section

namespace SpontaneousStochasticity.BlockExpansion.ConditionalGradient

open MeasureTheory Homogenization Grad Algsuperdiff.Frozen.Assumptions
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {hP : ShellLaw d γ cstar P}

variable {p q r a c : ℝ} {X Y : ShellSequence d → ℝ≥0∞}
variable {E : Type*} [TopologicalSpace E] [ContinuousENorm E] {f : ShellSequence d → E}

lemma mm (h : Moment P p a f) : MemLp f (ENNReal.ofReal p) P.toMeasure :=
  h.trans_lt ENNReal.ofReal_lt_top

lemma lower (h : Moment P p a f) (hp : q ≤ p) : Moment P q a f :=
  (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hp)).trans h

lemma raise (h : Moment P p a f) (ha : a ≤ c) : Moment P p c f :=
  h.trans (ENNReal.ofReal_le_ofReal ha)

lemma size (h : Moment P p a f) : Moment P p a (fun ω => ‖f ω‖ₑ) := by
  unfold Moment
  rw [eLpNorm_enorm f (mm h).aestronglyMeasurable]
  exact h

lemma bound (h : Moment P p a X) (hm : AEStronglyMeasurable f P.toMeasure)
    (he : ∀ᵐ ω ∂P.toMeasure, ‖f ω‖ₑ ≤ X ω) : Moment P p a f :=
  (eLpNorm_mono_enorm_ae (g := X) hm he).trans h

lemma fin (h : Moment P p a X) (hp : 1 ≤ p) : ∀ᵐ ω ∂P.toMeasure, X ω < ∞ := by
  have hi := mm (lower h hp)
  rw [ENNReal.ofReal_one, memLp_one_iff_integrable] at hi
  exact ae_lt_top' hi.aestronglyMeasurable.aemeasurable hi.hasFiniteIntegral.ne

lemma plus (hx : Moment P p a X) (hy : Moment P p c Y) (hp : 1 ≤ p)
    (ha : 0 ≤ a) (hc : 0 ≤ c) : Moment P p (a+c) (fun ω => X ω + Y ω) := by
  unfold Moment
  rw [ENNReal.ofReal_add ha hc]
  exact (eLpNorm_add_le (f := X) (g := Y)
    (by simpa using ENNReal.ofReal_le_ofReal hp : 1 ≤ ENNReal.ofReal p)).trans (add_le_add hx hy)

lemma scale (hx : Moment P p a X) (hc : 0 ≤ c) :
    Moment P p (c*a) (fun ω => ENNReal.ofReal c * X ω) := by
  unfold Moment
  rw [ENNReal.ofReal_mul hc]
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (g := X) (c := ENNReal.ofReal c) _
    (aemeasurable_const.mul (mm hx).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => le_rfl)).trans (mul_le_mul_right hx _)

lemma real_size (hx : Moment P p a X) (hp : 1 ≤ p) :
    Moment P p a (fun ω => (X ω).toReal) := by
  apply bound hx (mm hx).aestronglyMeasurable.aemeasurable.ennreal_toReal.aestronglyMeasurable
  filter_upwards [fin hx hp] with ω h
  rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h.ne]

/-- Hölder’s inequality for the extended nonnegative random sizes of the local estimates. -/
lemma times (hx : Moment P p a X) (hy : Moment P q c Y) (ha : 0 ≤ a)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 0 < r) (ht : p⁻¹ + q⁻¹ = r⁻¹) :
    Moment P r (a*c) (fun ω => X ω * Y ω) := by
  have ht' : Real.HolderTriple p q r := ⟨ht, zero_lt_one.trans_le hp, zero_lt_one.trans_le hq⟩
  have := ht'.ennrealOfReal
  let x := fun ω => (X ω).toReal
  let y := fun ω => (Y ω).toReal
  have hh : Moment P r (a*c) (x • y) := by
    unfold Moment
    rw [ENNReal.ofReal_mul ha]
    exact (eLpNorm_smul_le_mul_eLpNorm_of_pos (p := ENNReal.ofReal p) (q := ENNReal.ofReal q)
      (ENNReal.ofReal_pos.mpr hr)).trans (mul_le_mul' (real_size hx hp) (real_size hy hq))
  refine bound (size hh)
    ((mm hx).aestronglyMeasurable.aemeasurable.mul
      (mm hy).aestronglyMeasurable.aemeasurable).aestronglyMeasurable ?_
  filter_upwards [fin hx hp, fin hy hq] with ω h k
  change X ω * Y ω ≤ ‖x ω * y ω‖ₑ
  simp only [x, y, ← ofReal_norm, Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal h.ne, ENNReal.ofReal_toReal k.ne, le_refl]

lemma of_nonneg {z : ShellSequence d → ℝ} (hz : Moment P p a z) (hn : ∀ ω, 0 ≤ z ω) :
    Moment P p a (fun ω => ENNReal.ofReal (z ω)) := by
  simpa only [← ofReal_norm, Real.norm_of_nonneg (hn _)] using size hz

lemma one (P : ProbabilityMeasure (ShellSequence d)) (hp : 0 < p) :
    Moment P p 1 (fun _ => (1 : ℝ≥0∞)) := by
  unfold Moment
  rw [eLpNorm_const _ (ENNReal.ofReal_pos.mpr hp).ne' (IsProbabilityMeasure.ne_zero _)]
  simp

lemma spatial_meas {Z : ShellSequence d → Vec d → HilbertVec d}
    (hm : Measurable (Function.uncurry Z)) (V : Set (Vec d))
    [IsFiniteMeasure ((volume V)⁻¹ • volume.restrict V)] :
    Measurable (fun ω => spatialL2 V (Z ω)) := by
  let η := (volume V)⁻¹ • volume.restrict V
  have he (ω : ShellSequence d) := eLpNorm_eq_lintegral_rpow_enorm_toReal
    (μ := η) (p := 2) (by norm_num) (by norm_num)
    (hm.comp (measurable_const (a := ω) |>.prodMk measurable_id)).aestronglyMeasurable
  unfold spatialL2
  change Measurable (fun ω => eLpNorm (fun x => Function.uncurry Z (ω, x)) 2 η)
  simp_rw [show ∀ ω, eLpNorm (fun x => Function.uncurry Z (ω, x)) 2 η =
    (∫⁻ x, ‖Z ω x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂η) ^ (1 / (2 : ℝ≥0∞).toReal) from he]
  exact (Measurable.lintegral_prod_right (hm.enorm.pow_const _)).pow_const _

lemma prob (x : Vec d) (m : ℤ) :
    IsProbabilityMeasure ((volume (cube x m))⁻¹ • volume.restrict (cube x m)) := by
  constructor
  rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, vol]
  exact ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top

/-- A sixth moment at the origin controls the sixth moment of the normalized
spatial square norm by stationarity. -/
lemma spatial_six (hP : ShellLaw d γ cstar P) {Z : ShellSequence d → HilbertVec d}
    (hm : Measurable Z) (hz : Moment P 6 a Z) (m : ℤ) :
    Moment P 6 a (fun ω => spatialL2 (cube 0 m) (shellRealization Z ω)) := by
  let V := cube (0 : Vec d) m
  let η := (volume V)⁻¹ • volume.restrict V
  have : IsProbabilityMeasure η := prob 0 m
  have hi := (spatial_meas (measurable_shellRealization hm) V).aestronglyMeasurable (μ := P.toMeasure)
  have hp (ω : ShellSequence d) :
      ‖spatialL2 V (shellRealization Z ω)‖ₑ ^ (6 : ℝ) ≤
        ∫⁻ x, ‖shellRealization Z ω x‖ₑ ^ (6 : ℝ) ∂η := by
    have hl := eLpNorm_le_eLpNorm_of_exponent_le (μ := η) (f := shellRealization Z ω)
      (by norm_num : (2 : ℝ≥0∞) ≤ 6)
    refine (ENNReal.rpow_le_rpow hl (by norm_num : (0 : ℝ) ≤ 6)).trans_eq ?_
    have hω : Measurable (shellRealization Z ω) :=
      (measurable_shellRealization hm).comp (measurable_const.prodMk measurable_id)
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hω.aestronglyMeasurable,
      show (6 : ℝ≥0∞).toReal = 6 by norm_num, ← ENNReal.rpow_mul,
      show (1 / 6 : ℝ) * 6 = 1 by norm_num, ENNReal.rpow_one]
  let T := Function.uncurry (shellRealization (id : ShellSequence d → ShellSequence d))
  have hT : Measurable T := measurable_shellRealization measurable_id
  have hf : Measurable (fun ω => ‖Z ω‖ₑ ^ (6 : ℝ)) := hm.enorm.pow_const _
  have he : (∫⁻ ω, ∫⁻ x, ‖shellRealization Z ω x‖ₑ ^ (6 : ℝ) ∂η ∂P.toMeasure) =
      ∫⁻ ω, ‖Z ω‖ₑ ^ (6 : ℝ) ∂P.toMeasure := by
    refine (lintegral_prod _ (μ := P.toMeasure) (ν := η) (hf.comp hT).aemeasurable).symm.trans ?_
    refine (lintegral_map (μ := P.toMeasure.prod η) hf hT).symm.trans ?_
    rw [map_shell_shift_prod hP η, measure_univ, one_smul]
  refine le_trans ?_ hz
  rw [ENNReal.ofReal_ofNat, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hi,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hm.aestronglyMeasurable,
    show (6 : ℝ≥0∞).toReal = 6 by norm_num]
  exact ENNReal.rpow_le_rpow ((lintegral_mono hp).trans_eq he) (by norm_num)

def sm (ζ : Vec d → ℝ) (m : ℤ) (G : ShellGradientL2 P) (ω : ShellSequence d) (x : Vec d) :=
  smooth ζ m (fun y => (shellRealization G ω y).toVec) x

lemma sm_eq (ζ : Vec d → ℝ) (m : ℤ) (G : ShellGradientL2 P) :
    sm ζ m G = shellRealization (avg ζ m G) := by
  funext ω x
  have he : (fun y => y + x) ⁻¹' cube x m = cube 0 m := by
    rw [cube, cube, Classical.openCube_eq_supBall _ (by positivity),
      Classical.openCube_eq_supBall _ (by positivity)]
    ext y
    simp [Metric.mem_ball, dist_eq_norm]
  have hi := (measurePreserving_add_right (volume : Measure (Vec d)) x).setIntegral_preimage_emb
    (Homeomorph.addRight x).measurableEmbedding
    (fun y => Radial.radialMollifier ζ m (x-y) • shellRealization G ω y) (cube x m)
  rw [he] at hi
  refine hi.symm.trans ?_
  simp only [shellRealization, avg, Compare.comparison_translate_add, sub_add_eq_sub_sub,
    sub_self, zero_sub, sub_right_comm]

/-- Translate a mollified gradient estimate from the origin to every point
and average it over the cube two scales above the cutoff. -/
lemma sm_moments (hP : ShellLaw d γ cstar P) {ζ : Vec d → ℝ} (hζ : IsKernel ζ)
    (m : ℤ) (G : ShellGradientL2 P) (hz : Moment P 6 a (fun ω => sm ζ m G ω 0)) :
    (∀ x, Moment P 6 a (fun ω => sm ζ m G ω x)) ∧
    Moment P 6 a (fun ω => spatialL2 (cube 0 (m+2)) (sm ζ m G ω)) := by
  rw [sm_eq] at hz ⊢
  simp only [shellRealization, shift_zero] at hz
  have hm : Measurable (avg ζ m G) :=
    (((kernel_cont hζ m).measurable.comp measurable_snd).stronglyMeasurable.smul
      (measurable_shellRealization (Lp.stronglyMeasurable G).measurable).stronglyMeasurable
      ).integral_prod_right.measurable
  refine ⟨fun x => ?_, spatial_six hP hm hz _⟩
  exact (eLpNorm_comp_measurePreserving hm.aestronglyMeasurable
    (Shell.measurePreserving_translate hP x)).le.trans hz

lemma projected {J T X : ShellSequence d → HilbertVec d} {m : ℤ} {K : ℝ} (hk : 0 < K)
    (hr : ∀ F : ShellGradientL2 P, MemLp (⇑F) (ENNReal.ofReal 6) P.toMeasure →
      eLpNorm (⇑(Compare.comparisonProjection P F)) (ENNReal.ofReal 6) P.toMeasure ≤
        ENNReal.ofReal K * eLpNorm (⇑F) (ENNReal.ofReal 6) P.toMeasure)
    {α : ℝ} (hα : |α| = 1) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hj : Moment P 6 a J) (ht : Moment P 8 c T)
    (hx : NegProjection P X (fun ω => J ω + α • P.toMeasure[T | old d m] ω)) :
    Moment P 6 (K*(a+c)) X := by
  obtain ⟨F, hF, hX⟩ := hx
  have ht' : Moment P 6 c (P.toMeasure[T | old d m]) :=
    (eLpNorm_condExp_le_eLpNorm _ (by norm_num : 1 ≤ ENNReal.ofReal 6)).trans
      (lower ht (by norm_num))
  have hf : Moment P 6 (a+c) (⇑F) := by
    refine bound (plus (size hj) (size ht') (by norm_num) ha hc)
      (Lp.stronglyMeasurable F).aestronglyMeasurable ?_
    filter_upwards [hF] with ω he
    rw [he]
    refine (enorm_add_le _ _).trans ?_
    simp only [← ofReal_norm, norm_smul, Real.norm_eq_abs, hα, one_mul, le_refl]
  unfold Moment
  rw [eLpNorm_congr_ae (hX.trans (Lp.coeFn_neg _)), eLpNorm_neg, ENNReal.ofReal_mul hk.le]
  exact (hr F (mm hf)).trans (mul_le_mul_right hf _)

end SpontaneousStochasticity.BlockExpansion.ConditionalGradient
