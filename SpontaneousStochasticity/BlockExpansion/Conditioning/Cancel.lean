module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Expansion
public import SpontaneousStochasticity.BlockExpansion.Conditioning.Fields
import SpontaneousStochasticity.BlockExpansion.Conditioning.Gradient
import SpontaneousStochasticity.BlockExpansion.Conditioning.Load
import SpontaneousStochasticity.BlockExpansion.Conditioning.Norm

/-! # Cancellations for the frozen variation and the old load -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Conditioning

open MeasureTheory Homogenization Pairing Algsuperdiff.Frozen.Assumptions
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {hP : ShellLaw d γ cstar P}

variable (b : Expansion hP)

theorem w_meas : Measurable (Function.uncurry b.w) := b.top.1.sub b.old.1

theorem w_cont : ∀ᵐ ω ∂P.toMeasure, Continuous (b.w ω) ∧ b.w ω 0 = 0 := by
  filter_upwards [b.top.2.2, b.old.2.2] with ω h k
  exact ⟨h.1.sub k.1, by simp only [Expansion.w, Pi.sub_apply, h.2.1, k.2.1, sub_self]⟩

theorem w_regular (hu : Regular P (b.Q 5) b.u) (hv : Regular P (b.Q 5) b.v) :
    Regular P (b.Q 5) b.w := by
  have hc := (w_cont b).mono fun _ h => h.1.continuousOn (s := closure (b.Q 5))
  refine ⟨w_meas b, hc, memLp_iff.mpr (lt_of_le_of_lt (eLpNorm_mono_enorm_ae
    (supN_meas (section_meas (w_meas b)) hc).aestronglyMeasurable ?_)
    (hv.bound.add hu.bound).eLpNorm_lt_top)⟩
  filter_upwards with ω
  simp only [enorm_eq_self, Pi.add_apply]
  refine iSup_le fun x => iSup_le fun hx => ?_
  exact enorm_sub_le.trans (add_le_add (le_iSup_of_le x (le_iSup_of_le hx le_rfl))
    (le_iSup_of_le x (le_iSup_of_le hx le_rfl)))

theorem rem_meas : Measurable (Function.uncurry b.remainder) := by
  have hq := (HilbertVec.continuousLinearEquivVec d).continuous.measurable.comp
    (Lp.stronglyMeasurable b.q).measurable
  change Measurable (fun z : ShellSequence d × Vec d =>
    b.w z.1 z.2 - ∑ i, (b.q z.1).toVec i * b.basis i z.1 z.2)
  exact (w_meas b).sub (Finset.measurable_sum _ fun i _ =>
    (((measurable_pi_apply i).comp hq).comp measurable_fst).mul (b.axes i).1)

theorem rem_grad_meas : Measurable (Function.uncurry b.remainderGrad) := by
  have hq := (HilbertVec.continuousLinearEquivVec d).continuous.measurable.comp
    (Lp.stronglyMeasurable b.q).measurable
  change Measurable (fun z : ShellSequence d × Vec d =>
    b.dw z.1 z.2 - ∑ i, (b.q z.1).toVec i • gradient hP b.ν b.m b.adj (basisVec i) z.1 z.2)
  exact (dw_meas b).sub (Finset.measurable_sum _ fun i _ =>
    (((measurable_pi_apply i).comp hq).comp measurable_fst).smul (grad_meas _ _ _ _))

theorem rem_cont :
    ∀ᵐ ω ∂P.toMeasure, Continuous (b.remainder ω) ∧ b.remainder ω 0 = 0 := by
  filter_upwards [w_cont b, ae_all_iff.mpr (fun i => (b.axes i).2.2)] with ω hw hb
  refine ⟨hw.1.sub (continuous_finsetSum _ fun i _ => continuous_const.mul (hb i).1), ?_⟩
  simp [Expansion.remainder, hw.2, fun i => (hb i).2.1]

@[expose] def NewSlope : Prop :=
  AEStronglyMeasurable[Shell.restrictionSigma (Set.Ioc b.m (b.m + b.h)) Set.univ]
    (⇑b.q) P.toMeasure ∧ (∫ ω, b.q ω ∂P.toMeasure) = 0

private theorem high_eq {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    {f : ShellSequence d → E}
    (hf : Measurable[Shell.restrictionSigma (Set.Ioc b.m (b.m + b.h)) Set.univ] f)
    (ω η : ShellSequence d) : f (joinAt b.m ω η) = f η := by
  obtain ⟨s, _, hs⟩ := hf (measurableSet_singleton (f η))
  change joinAt b.m ω η ∈ f ⁻¹' {f η}
  rw [← hs]
  apply Set.mem_preimage.mpr
  have he : (fun p : Set.Ioc b.m (b.m + b.h) × (Set.univ : Set (Vec d)) =>
      joinAt b.m ω η p.1 p.2) = fun p => η p.1 p.2 := by
    funext p
    rw [show joinAt b.m ω η p.1 = η p.1 from ite_eq_right (not_le.mpr p.1.property.1)]
  rw [he]
  have h : η ∈ f ⁻¹' {f η} := rfl
  rw [← hs] at h
  exact h

theorem slope_on_fibers (hq : NewSlope b) :
    ∀ᵐ ω ∂P.toMeasure, ∀ᵐ η ∂P.toMeasure, b.q (joinAt b.m ω η) = b.q η := by
  filter_upwards [join_ae hP b.m hq.1.ae_eq_mk] with ω h
  filter_upwards [h, hq.1.ae_eq_mk] with η he he'
  exact he.trans ((high_eq b hq.1.measurable_mk ω η).trans he'.symm)

theorem q_mem (i : Fin d) : MemLp (fun ω => (b.q ω).toVec i) 2 P.toMeasure :=
  component ((HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap.comp_memLp'
    (Lp.memLp b.q)) i

theorem q_center (hq : NewSlope b) (i : Fin d) :
    (∫ ω, (b.q ω).toVec i ∂P.toMeasure) = 0 := by
  let L := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp
    (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap
  exact (L.integral_comp_comm ((Lp.memLp b.q).integrable (by norm_num))).trans
    ((congrArg L hq.2).trans (map_zero L))

/-- The frozen slope has zero average on each old sample outside one null set.
The identity holds simultaneously at all points of the closed cube. -/
theorem cancel_frozen (hw : Regular P (b.Q 5) b.w) (hq : NewSlope b) :
    ∀ᵐ ω ∂P.toMeasure, ∀ x ∈ closure (b.Q 5),
      bar P b.m b.w ω x = bar P b.m b.remainder ω x := by
  filter_upwards [hw.on_fibers hP b.m, slope_on_fibers b hq] with ω h he
  intro x hx
  let S := fun i η => (b.q η).toVec i * b.basis i ω x
  have hi (i) : Integrable (S i) P.toMeasure :=
    ((q_mem b i).integrable (by norm_num)).mul_const _
  have hs : (∫ η, ∑ i, S i η ∂P.toMeasure) = 0 := by
    rw [integral_finsetSum _ fun i _ => hi i]
    simp only [S, integral_mul_const, q_center b hq, zero_mul, Finset.sum_const_zero]
  have e : (fun η => b.remainder (joinAt b.m ω η) x) =ᵐ[P.toMeasure]
      fun η => b.w (joinAt b.m ω η) x - ∑ i, S i η := by
    filter_upwards [he] with η eη
    simp only [Expansion.remainder, eη, S, fun i => join_low_eq ((b.axes i).2.1 x) ω η]
  unfold bar mean
  rw [integral_congr_ae e, integral_sub ((h.2 x hx).integrable (by norm_num))
    (integrable_finsetSum _ fun i _ => hi i), hs, sub_zero]

theorem cancel_old (hv : Regular P (b.Q 5) (b.load b.v)) (hu : Regular P (b.Q 5) (b.load b.u)) :
    ∀ᵐ ω ∂P.toMeasure, ∀ x ∈ closure (b.Q 5),
      bar P b.m (b.load b.v) ω x = bar P b.m (b.load b.w) ω x := by
  filter_upwards [hv.on_fibers hP b.m, hu.on_fibers hP b.m] with ω h k
  intro x hx
  have he := old_load_mean b ω x
  unfold bar mean at *
  simp_rw [load_sub]
  rw [integral_sub ((h.2 x hx).integrable (by norm_num))
    ((k.2 x hx).integrable (by norm_num)), he, sub_zero]

/-- Both conditional cancellations hold at every fixed point of the closed cube. -/
theorem identities (hw : Regular P (b.Q 5) b.w) (hq : NewSlope b)
    (hb : ∀ i, Regular P (b.Q 5) (b.basis i))
    (hv : Regular P (b.Q 5) (b.load b.v)) (hu : Regular P (b.Q 5) (b.load b.u)) :
    ∀ x ∈ closure (b.Q 5), Integrable (fun ω => b.remainder ω x) P.toMeasure ∧
      Integrable (fun ω => b.load b.w ω x) P.toMeasure ∧
      (fun ω => bar P b.m b.w ω x) =ᵐ[P.toMeasure]
        P.toMeasure[fun ω => b.remainder ω x | Shell.lowerSigma b.m Set.univ] ∧
      (fun ω => bar P b.m (b.load b.v) ω x) =ᵐ[P.toMeasure]
        P.toMeasure[fun ω => b.load b.w ω x | Shell.lowerSigma b.m Set.univ] := by
  intro x hx
  have hr : Integrable (fun ω => b.remainder ω x) P.toMeasure :=
    ((hw.point hx).integrable (by norm_num)).sub (integrable_finsetSum _ fun i _ =>
      (q_mem b i).integrable_mul ((hb i).point hx))
  have hl : Integrable (fun ω => b.load b.w ω x) P.toMeasure := by
    simp_rw [load_sub]
    exact ((hv.point hx).integrable (by norm_num)).sub ((hu.point hx).integrable (by norm_num))
  exact ⟨hr, hl, Filter.EventuallyEq.trans ((cancel_frozen b hw hq).mono fun _ h => h x hx)
    (bar_cond hP b.m (rem_meas b) hr), Filter.EventuallyEq.trans ((cancel_old b hv hu).mono fun _ h => h x hx)
      (bar_cond hP b.m (load_meas b (w_meas b)) hl)⟩

end SpontaneousStochasticity.BlockExpansion.Conditioning
