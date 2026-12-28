module

public import SpontaneousStochasticity.BlockExpansion.Conditioning.Weak
public import SpontaneousStochasticity.BlockExpansion.Conditioning.Holder
public import SpontaneousStochasticity.BlockExpansion.Conditioning.Tail
import SpontaneousStochasticity.BlockExpansion.Conditioning.Norm

/-! # Square-integrable fields on compact windows -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Conditioning

open MeasureTheory Homogenization Pairing Algsuperdiff.Frozen.Assumptions
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {hP : ShellLaw d γ cstar P}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  {U : Set (Vec d)} {f : ShellSequence d → Vec d → V}

@[expose] noncomputable def bar (P : ProbabilityMeasure (ShellSequence d)) (m : ℤ)
    (f : ShellSequence d → Vec d → V) (ω : ShellSequence d) :=
  mean P.toMeasure (fun η => f (joinAt m ω η))

omit [NormedSpace ℝ V] in
theorem section_meas (hf : Measurable (Function.uncurry f)) (x : Vec d) :
    StronglyMeasurable (fun ω => f ω x) :=
  (hf.comp (measurable_id.prodMk measurable_const)).stronglyMeasurable

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [BorelSpace V] [SecondCountableTopology V] in
theorem fiber_meas (hf : Measurable (Function.uncurry f)) (m : ℤ) (ω : ShellSequence d) :
    Measurable (Function.uncurry fun η => f (joinAt m ω η)) :=
  hf.comp (((joinAt_meas m).comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)

theorem bar_meas (hf : Measurable (Function.uncurry f)) (m : ℤ) :
    Measurable (Function.uncurry (bar P m f)) := by
  let g := fun t : (ShellSequence d × Vec d) × ShellSequence d =>
    f (joinAt m t.1.1 t.2) t.1.2
  have hg : Measurable g := hf.comp (((joinAt_meas m).comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
    (measurable_snd.comp measurable_fst))
  exact hg.stronglyMeasurable.integral_prod_right'.measurable

/-- At each fixed point, the averaged field represents the conditional expectation. -/
theorem bar_cond [CompleteSpace V] (law : ShellLaw d γ cstar P) (m : ℤ)
    (hf : Measurable (Function.uncurry f)) {x : Vec d}
    (hi : Integrable (fun ω => f ω x) P.toMeasure) :
    (fun ω => bar P m f ω x) =ᵐ[P.toMeasure]
      P.toMeasure[fun ω => f ω x | Shell.lowerSigma m Set.univ] :=
  avg_cond law m hi (section_meas hf x)

omit [NormedSpace ℝ V] in
theorem slice_spatial (U : Set (Vec d)) (hf : Measurable (Function.uncurry f)) :
    AEStronglyMeasurable (fun ω => spatialL2 U (f ω)) P.toMeasure := by
  let ν := (volume U)⁻¹ • volume.restrict U
  exact (slice_norm (μ := P.toMeasure) (ν := ν) hf.aestronglyMeasurable
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).1

omit [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] in
theorem spatial_mem (hv : volume U ≠ ∞)
    (h : MemLp (Function.uncurry f) 2 (P.toMeasure.prod (volume.restrict U))) :
    MemLp (fun ω => spatialL2 U (f ω)) 2 P.toMeasure := by
  have t := (slice_norm h.aestronglyMeasurable
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).2.trans_lt h.eLpNorm_lt_top
  by_cases hz : volume U = 0
  · have e : (fun ω => spatialL2 U (f ω)) = 0 := by
      funext ω
      simp [spatialL2, Measure.restrict_eq_zero.mpr hz]
    rw [e]
    exact MemLp.zero
  have e (ω) : spatialL2 U (f ω) =
      (volume U)⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm (f ω) 2 (volume.restrict U) :=
    eLpNorm_smul_measure_of_ne_zero (ENNReal.inv_ne_zero.mpr hv) _ _ _
  simp_rw [e]
  apply memLp_iff.mpr
  have hm := aestronglyMeasurable_of_eLpNorm_ne_top t.ne
  refine lt_of_le_of_lt (scale_bound ((aemeasurable_const.mul hm.aemeasurable).aestronglyMeasurable)
    (g := fun ω => eLpNorm (f ω) 2 (volume.restrict U))
    (c := (volume U)⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal) (by simp))
    (ENNReal.mul_lt_top ?_ t)
  exact ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg (ENNReal.inv_ne_top.mpr hz)

omit [NormedSpace ℝ V] in
/-- A square-integrable space and sample field remains square integrable in space
and the upper shells for almost every fixed lower sample. -/
theorem join_prod (law : ShellLaw d γ cstar P) (m : ℤ)
    (hf : Measurable (Function.uncurry f))
    (h : MemLp (Function.uncurry f) 2 (P.toMeasure.prod (volume.restrict U))) :
    ∀ᵐ ω ∂P.toMeasure, MemLp (Function.uncurry fun η => f (joinAt m ω η)) 2
      (P.toMeasure.prod (volume.restrict U)) := by
  have t := (slice_norm h.aestronglyMeasurable
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).2.trans_lt h.eLpNorm_lt_top
  filter_upwards [join_memLp law m (memLp_iff.mpr t)] with ω hω
  apply memLp_iff.mpr
  rw [← (slice_norm (fiber_meas hf m ω).aestronglyMeasurable
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).2]
  exact hω.eLpNorm_lt_top

/-- A continuous field on a closed window, with a square-integrable uniform norm. -/
structure Regular (P : ProbabilityMeasure (ShellSequence d)) (U : Set (Vec d))
    (f : ShellSequence d → Vec d → V) : Prop where
  joint : Measurable (Function.uncurry f)
  cont : ∀ᵐ ω ∂P.toMeasure, ContinuousOn (f ω) (closure U)
  bound : MemLp (fun ω => supN U (f ω)) 2 P.toMeasure

namespace Regular

theorem point (h : Regular P U f) {x : Vec d} (hx : x ∈ closure U) :
    MemLp (fun ω => f ω x) 2 P.toMeasure :=
  (mean_cont (section_meas h.joint) h.cont h.bound).2 x hx

omit [NormedSpace ℝ V] in
theorem product (h : Regular P U f) [IsFiniteMeasure (volume.restrict U)] :
    MemLp (Function.uncurry f) 2 (P.toMeasure.prod (volume.restrict U)) := by
  have hr := memLp_iff.mpr ((real_norm h.bound.aestronglyMeasurable 2).trans_lt
    h.bound.eLpNorm_lt_top)
  apply (hr.comp_fst (volume.restrict U)).mono h.joint.aestronglyMeasurable
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := P.toMeasure)
    (ν := volume.restrict U)).ae (finite_ae h.bound.eLpNorm_lt_top)
  have h2 := (measurePreserving_snd (μ := P.toMeasure) (ν := volume.restrict U)).quasiMeasurePreserving.ae
    ((ae_restrict_mem (μ := volume) isClosed_closure.measurableSet).filter_mono
      (ae_mono (Measure.restrict_mono (subset_closure (s := U)) le_rfl)))
  filter_upwards [h1, h2] with z hz hx
  refine le_trans ?_ (Real.le_norm_self _)
  apply (ENNReal.ofReal_le_iff_le_toReal hz.ne).mp
  rw [ofReal_norm]
  exact le_iSup_of_le z.2 (le_iSup_of_le hx le_rfl)

theorem on_fibers (h : Regular P U f) (law : ShellLaw d γ cstar P) (m : ℤ) :
    ∀ᵐ ω ∂P.toMeasure, ContinuousOn (bar P m f ω) (closure U) ∧
      ∀ x ∈ closure U, MemLp (fun η => f (joinAt m ω η) x) 2 P.toMeasure := by
  filter_upwards [join_ae law m h.cont, join_memLp law m h.bound] with ω hc hb
  exact mean_cont (section_meas (fiber_meas h.joint m ω)) hc hb

end Regular

end SpontaneousStochasticity.BlockExpansion.Conditioning
