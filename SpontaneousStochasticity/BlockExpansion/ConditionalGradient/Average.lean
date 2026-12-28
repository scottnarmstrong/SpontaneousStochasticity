module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Expansion
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Shell.SampleSpace
import SpontaneousStochasticity.Shell.Actions

/-! # Conditional averaging of stationary fields -/

@[expose] public section
noncomputable section

namespace SpontaneousStochasticity.BlockExpansion.ConditionalGradient

open MeasureTheory Homogenization Grad Algsuperdiff.Frozen.Assumptions
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {hP : ShellLaw d γ cstar P}

abbrev old (d : ℕ) (m : ℤ) := Shell.lowerSigma (d := d) m Set.univ

lemma old_le (m : ℤ) : old d m ≤ MeasurableSpace.pi :=
  Shell.restrictionSigma_le_ambient _ _

lemma shift_zero (ω : ShellSequence d) : ShellField.translateSequence 0 ω = ω := by
  funext k
  apply ShellField.ext
  intro x
  simp only [ShellField.translateSequence_apply, ShellField.translate_apply, add_zero]

lemma eval_meas {I : Set ℤ} {n : ℤ} (hn : n ∈ I) (x : Vec d) :
    @Measurable _ _ (Shell.restrictionSigma I Set.univ) _ (fun ω : ShellSequence d => ω n x) := by
  rw [Shell.restrictionSigma_eq_iSup, measurable_iff_comap_le]
  exact le_iSup_of_le n (le_iSup_of_le hn (le_iSup_of_le x
    (le_iSup_of_le (Set.mem_univ _) le_rfl)))

/-- Translation is jointly measurable for the old shell σ-field and the spatial variable. -/
lemma shift_joint (m : ℤ) :
    @Measurable _ _ ((old d m).prod inferInstance) (old d m)
      (fun p : ShellSequence d × Vec d => ShellField.translateSequence p.2 p.1) := by
  let : MeasurableSpace (ShellSequence d) := old d m
  rw [measurable_iff_comap_le]
  conv_lhs => rw [old, Shell.lowerSigma, Shell.restrictionSigma_eq_iSup,
    MeasurableSpace.comap_iSup]
  refine iSup_le fun n => ?_
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup_le fun hn => iSup_le fun x => iSup_le fun _ => ?_
  have hn' : Measurable (fun ω : ShellSequence d => ω n) :=
    Shell.measurable_shellField_iff_eval.2 (eval_meas (I := Set.Iic m) hn)
  have hh : Measurable (fun p : ShellSequence d × Vec d =>
      p.2 +ᵥ ShellField.valuePath (p.1 n)) :=
    ShellField.measurable_vadd_joint.comp
      (measurable_snd.prodMk (ShellField.measurable_valuePath.comp (hn'.comp measurable_fst)))
  exact ((continuous_eval_const x).measurable.comp hh).comap_le

lemma shift_old (m : ℤ) (x : Vec d) :
    @Measurable _ _ (old d m) (old d m) (ShellField.translateSequence x) :=
  (shift_joint m).comp (measurable_id.prodMk measurable_const)

lemma shift_set (hP : ShellLaw d γ cstar P) (x : Vec d) (s : Set (ShellSequence d))
    (hs : MeasurableSet s) {f : ShellSequence d → HilbertVec d} (hf : Integrable f P.toMeasure) :
    ∫ ω in s, f (ShellField.translateSequence x ω) ∂P.toMeasure =
      ∫ ω in ShellField.translateSequence (-x) ⁻¹' s, f ω ∂P.toMeasure := by
  have hp := Shell.measurePreserving_translate hP (-x)
  have hi := (Shell.measurePreserving_translate hP x).integrable_comp_of_integrable hf
  have he := integral_map hp.measurable.aemeasurable
    (show AEStronglyMeasurable (s.indicator (f ∘ ShellField.translateSequence x))
      (Measure.map (ShellField.translateSequence (-x)) P.toMeasure) from
      by rw [hp.map_eq]; exact (hi.indicator hs).aestronglyMeasurable)
  rw [hp.map_eq] at he
  rw [← integral_indicator hs, ← integral_indicator (hp.measurable hs)]
  refine he.trans ?_
  apply integral_congr_ae
  filter_upwards with ω
  simp only [Function.comp_apply, Set.indicator, Set.mem_preimage,
    Compare.comparison_translate_add, add_neg_cancel, shift_zero]
  rfl

/-- The conditional mean of a translated observable is its translated conditional mean. -/
lemma shift_cond (hP : ShellLaw d γ cstar P) (m : ℤ) (x : Vec d)
    {f : ShellSequence d → HilbertVec d} (hf : Integrable f P.toMeasure) :
    (fun ω => P.toMeasure[f | old d m] (ShellField.translateSequence x ω)) =ᵐ[P.toMeasure]
      P.toMeasure[fun ω => f (ShellField.translateSequence x ω) | old d m] := by
  have hp := Shell.measurePreserving_translate hP x
  refine ae_eq_condExp_of_forall_setIntegral_eq (old_le m) (hp.integrable_comp_of_integrable hf)
    (fun _ _ _ => (hp.integrable_comp_of_integrable integrable_condExp).integrableOn) ?_
    ((stronglyMeasurable_condExp.comp_measurable (shift_old m x)).aestronglyMeasurable)
  intro s hs _
  rw [shift_set hP x s (old_le m s hs) integrable_condExp, shift_set hP x s (old_le m s hs) hf]
  exact setIntegral_condExp (old_le m) hf (shift_old m (-x) hs)

lemma vol (x : Vec d) (m : ℤ) :
    volume (cube x m) = ENNReal.ofReal (((3 : ℝ) ^ m) ^ d) :=
  Classical.volume_openCube_side _ (by positivity)

lemma finite (x : Vec d) (m : ℤ) : IsFiniteMeasure (volume.restrict (cube x m)) := by
  constructor
  rw [Measure.restrict_apply_univ, vol]
  exact ENNReal.ofReal_lt_top

def avg (ζ : Vec d → ℝ) (m : ℤ) (f : ShellSequence d → HilbertVec d) (ω : ShellSequence d) :=
  ∫ y in cube 0 m, Radial.radialMollifier ζ m (0 - y) • shellRealization f ω y

lemma kernel_cont {ζ : Vec d → ℝ} (hζ : IsKernel ζ) (m : ℤ) :
    Continuous (fun y => Radial.radialMollifier ζ m (0 - y)) :=
  continuous_const.mul (hζ.1.continuous.comp (by fun_prop))

lemma avg_int (hP : ShellLaw d γ cstar P) {ζ : Vec d → ℝ} (hζ : IsKernel ζ) (m : ℤ)
    {f : ShellSequence d → HilbertVec d} (hf : Integrable f P.toMeasure) :
    Integrable (Function.uncurry fun ω y =>
      Radial.radialMollifier ζ m (0 - y) • shellRealization f ω y)
      (P.toMeasure.prod (volume.restrict (cube 0 m))) := by
  let := finite (0 : Vec d) m
  have hi := memLp_one_iff_integrable.mp (memLp_shellRealization
    (memLp_one_iff_integrable.mpr hf) hP (volume.restrict (cube 0 m)))
  have hc : IsCompact (closure (cube (0 : Vec d) m)) := by
    rw [cube, Classical.closure_openCube_eq_supClosedBall _ (by positivity)]
    exact isCompact_closedBall _ _
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (kernel_cont hζ m).continuousOn
  apply hi.bdd_smul C ((kernel_cont hζ m).measurable.comp measurable_snd).aestronglyMeasurable
  have hs : MeasurableSet (cube (0 : Vec d) m) := by
    rw [cube, Classical.openCube_eq_supBall _ (by positivity)]
    exact measurableSet_ball
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hs)] with p hp
  exact hC p.2 (subset_closure hp)

/-- Conditional expectation commutes with mollification of an integrable stationary
observable. Both iterated integrals agree on each old-shell event. -/
lemma avg_cond (hP : ShellLaw d γ cstar P) {ζ : Vec d → ℝ} (hζ : IsKernel ζ) (m : ℤ)
    {f : ShellSequence d → HilbertVec d} (hf : Integrable f P.toMeasure) :
    P.toMeasure[avg ζ m f | old d m] =ᵐ[P.toMeasure] avg ζ m (P.toMeasure[f | old d m]) := by
  have ha := avg_int hP hζ m hf
  have hb := avg_int hP hζ m (f := P.toMeasure[f | old d m]) integrable_condExp
  refine (ae_eq_condExp_of_forall_setIntegral_eq (old_le m) ha.integral_prod_left
    (fun _ _ _ => hb.integral_prod_left.integrableOn) ?_ ?_).symm
  · intro s hs _
    simp only [Function.uncurry]
    rw [integral_integral_swap (hb.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)),
      integral_integral_swap (ha.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl))]
    apply integral_congr_ae
    filter_upwards with y
    rw [integral_smul, integral_smul]
    exact congrArg (_ • ·) ((integral_congr_ae (ae_restrict_of_ae (shift_cond hP m y hf))).trans
      (setIntegral_condExp (old_le m)
        ((Shell.measurePreserving_translate hP y).integrable_comp_of_integrable hf) hs))
  · apply StronglyMeasurable.aestronglyMeasurable
    have h : @StronglyMeasurable _ _ _ ((old d m).prod inferInstance)
        (Function.uncurry fun ω y => Radial.radialMollifier ζ m (0 - y) •
          shellRealization (P.toMeasure[f | old d m]) ω y) :=
      ((kernel_cont hζ m).measurable.comp
        (@measurable_snd _ _ (old d m) _)).stronglyMeasurable.smul
          (stronglyMeasurable_condExp.comp_measurable (shift_joint m))
    exact @StronglyMeasurable.integral_prod_right _ _ _ (old d m) _ _ _ _ _ _ h

end SpontaneousStochasticity.BlockExpansion.ConditionalGradient
