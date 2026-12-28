module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Expansion
public import SpontaneousStochasticity.BlockExpansion.Conditioning.Fields
import SpontaneousStochasticity.BlockExpansion.Conditioning.Norm

/-! # Conditioning the stationary gradient -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Conditioning

open MeasureTheory Homogenization Pairing Algsuperdiff.Frozen.Assumptions
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {hP : ShellLaw d γ cstar P}

open Grad

theorem mp_integral {A V : Type*} [MeasurableSpace A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure A} {T : A → A} (h : MeasurePreserving T μ μ)
    {f : A → V} (hf : StronglyMeasurable f) :
    (∫ x, f (T x) ∂μ) = ∫ x, f x ∂μ := by
  exact (integral_map h.measurable.aemeasurable hf.aestronglyMeasurable).symm.trans
    (by rw [h.map_eq])

theorem avg_translate (law : ShellLaw d γ cstar P) (m : ℤ)
    {f : ShellSequence d → Vec d} (hf : Measurable f) (ω : ShellSequence d) (x : Vec d) :
    bar P m (shellRealization f) ω x = shellRealization (avg P m f) ω x := by
  let T := ShellField.translateSequence x
  have he (η) : T (joinAt m ω η) = joinAt m (T ω) (T η) := by
    funext k
    change ShellField.translate x (joinAt m ω η k) = _
    by_cases h : k ≤ m
    · simp only [joinAt, ite_eq_left h]; rfl
    · simp only [joinAt, ite_eq_right h]; rfl
  change (∫ η, f (T (joinAt m ω η)) ∂P.toMeasure) = _
  simp_rw [he]
  have hm : Measurable (fun η => f (joinAt m (T ω) η)) :=
    hf.comp ((joinAt_meas m).comp (measurable_const.prodMk measurable_id))
  exact mp_integral (Shell.measurePreserving_translate law x) hm.stronglyMeasurable

theorem avg_mem (law : ShellLaw d γ cstar P) (m : ℤ)
    {f : ShellSequence d → Vec d} (hf : Measurable f) (hi : MemLp f 2 P.toMeasure) :
    MemLp (avg P m f) 2 P.toMeasure := by
  have h := hi.comp_measurePreserving (joinAt_mp law m)
  have he := (slice_norm h.aestronglyMeasurable
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).2
  apply memLp_iff.mpr
  refine lt_of_le_of_lt (eLpNorm_mono_enorm_ae
    (hf.stronglyMeasurable.comp_measurable (joinAt_meas m)).integral_prod_right'.aestronglyMeasurable
    ?_) (he.trans_lt h.eLpNorm_lt_top)
  filter_upwards with ω
  rw [enorm_eq_self]
  exact enorm_mean _

theorem grad_meas (ν : Set.Ioi (0 : ℝ)) (m : ℤ) (adj : Bool) (e : Vec d) :
    Measurable (Function.uncurry (gradient hP ν m adj e)) :=
  measurable_const.add ((HilbertVec.continuousLinearEquivVec d).continuous.measurable.comp
    (measurable_shellRealization (Lp.stronglyMeasurable _).measurable))

theorem grad_origin (ν : Set.Ioi (0 : ℝ)) (m : ℤ) (adj : Bool) (e : Vec d) :
    MemLp (fun ω => gradient hP ν m adj e ω 0) 2 P.toMeasure :=
  (memLp_const e).add ((HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap.comp_memLp'
    ((Lp.memLp (correction hP ν m adj e)).comp_measurePreserving
      (Shell.measurePreserving_translate hP 0)))

variable (b : Expansion hP)

theorem dw_meas : Measurable (Function.uncurry b.dw) :=
  (grad_meas _ _ _ _).sub (grad_meas _ _ _ _)

theorem dw_origin : MemLp (fun ω => b.dw ω 0) 2 P.toMeasure :=
  (grad_origin _ _ _ _).sub (grad_origin _ _ _ _)

theorem dw_shift : b.dw = shellRealization (fun ω => b.dw ω 0) := by
  have he (ω : ShellSequence d) : ShellField.translateSequence 0 ω = ω := by
    funext k
    apply ShellField.ext
    intro x
    simp [ShellField.translateSequence_apply]
  funext ω x
  simp only [Expansion.dw, Pi.sub_apply, Expansion.dv, Expansion.du, gradient,
    Interfaces.Common.blockGradientRealization, shellRealization, he]

theorem dw_prod {U : Set (Vec d)} [IsFiniteMeasure (volume.restrict U)] :
    MemLp (Function.uncurry b.dw) 2 (P.toMeasure.prod (volume.restrict U)) := by
  rw [dw_shift]
  exact memLp_shellRealization (dw_origin b) hP _

/-- Translations commute with replacement of the upper shells. The average at zero
therefore gives the averaged gradient on almost every spatial slice. -/
theorem gradient_version :
    ∃ G : ShellGradientL2 P,
      ⇑G =ᵐ[P.toMeasure] P.toMeasure[fun ω => HilbertVec.ofVec (b.dw ω 0) |
        Shell.lowerSigma b.m Set.univ] ∧
      ∀ᵐ ω ∂P.toMeasure, (fun x => (shellRealization G ω x).toVec) =ᵐ[volume]
        bar P b.m b.dw ω := by
  let f := fun ω => b.dw ω 0
  have hf : Measurable f := (section_meas (dw_meas b) 0).measurable
  have hi := dw_origin b
  let L := HilbertVec.ofVecL d
  have ha := L.comp_memLp' (avg_mem hP b.m hf hi)
  let G := ha.toLp _
  have he : ⇑G =ᵐ[P.toMeasure] L ∘ avg P b.m f := ha.coeFn_toLp
  refine ⟨G, ?_, ?_⟩
  · refine he.trans (Filter.EventuallyEq.trans ?_ (avg_cond hP b.m
      ((L.comp_memLp' hi).integrable (by norm_num))
      (L.continuous.measurable.comp hf).stronglyMeasurable))
    filter_upwards [join_memLp hP b.m hi] with ω hω
    exact (L.integral_comp_comm (hω.integrable (by norm_num))).symm
  · filter_upwards [ae_ae_shellRealization_congr hP he] with ω hω
    filter_upwards [hω] with x hx
    rw [hx, dw_shift b, avg_translate hP b.m hf]
    rfl

theorem old_coeff (ω η : ShellSequence d) : b.a (joinAt b.m ω η) = b.a ω := by
  have he : (fun N => Blocks.retainedShellPartial b.m ∅ ∅ N (joinAt b.m ω η)) =
      (fun N => Blocks.retainedShellPartial b.m ∅ ∅ N ω) := by
    funext N
    unfold Blocks.retainedShellPartial
    apply Finset.sum_congr rfl
    intro k _
    rw [show joinAt b.m ω η (b.m - ↑k) = ω (b.m - ↑k) from
      ite_eq_left (by omega)]
  have hs : Blocks.retainedShellSum b.m ∅ ∅ (joinAt b.m ω η) =
      Blocks.retainedShellSum b.m ∅ ∅ ω := by
    unfold Blocks.retainedShellSum
    rw [he]
  funext x
  simp only [Expansion.a, coeff, signedSkew, hs]

theorem coeff_cont (ω : ShellSequence d) : Continuous (b.a ω) := by
  have hc := (Blocks.retainedShellSum b.m ∅ ∅ ω).continuous
  unfold Expansion.a coeff signedSkew
  split <;> first | exact continuous_const.add hc | exact continuous_const.add hc.neg

/-- The upper-shell averages solve the lower equation with the stationary gradient
obtained by conditioning at the origin. -/
theorem mean_equation (hw : Regular P (b.Q 5) b.w)
    (hf : Regular P (b.Q 5) (b.load b.v))
    (hs : ∀ᵐ ω ∂P.toMeasure, Solves (b.a ω) (b.Q 5) (b.w ω) (b.dw ω) (b.load b.v ω)) :
    ∃ g, b.MeanPair (bar P b.m b.w) g (bar P b.m (b.load b.v)) ∧
      (∀ᵐ ω ∂P.toMeasure, Solves (b.a ω) (b.Q 5) (bar P b.m b.w ω) (g ω)
        (bar P b.m (b.load b.v) ω)) ∧
      ∀ᵐ ω ∂P.toMeasure, g ω =ᵐ[volume] bar P b.m b.dw ω := by
  have : IsFiniteMeasure (volume.restrict (b.Q 5)) :=
    isFiniteMeasure_restrict.mpr (cube_vol _).2
  obtain ⟨G, hG, hg⟩ := gradient_version b
  refine ⟨fun ω x => (shellRealization G ω x).toVec,
    ⟨bar_meas hw.joint _, bar_meas hf.joint _, ?_, ?_, G, hG, rfl⟩, ?_, hg⟩
  · filter_upwards [hw.on_fibers hP b.m, hf.on_fibers hP b.m] with ω h k
    exact ⟨h.1, k.1⟩
  · intro x hx
    have h := (hw.point hx).integrable (by norm_num)
    have k := (hf.point hx).integrable (by norm_num)
    exact ⟨h, k, bar_cond hP b.m hw.joint h, bar_cond hP b.m hf.joint k⟩
  · filter_upwards [hg, join_prod hP b.m hw.joint hw.product,
      join_prod hP b.m (dw_meas b) (dw_prod b (U := b.Q 5)),
      join_prod hP b.m hf.joint hf.product, join_ae hP b.m hs] with ω he hu hd hF hsol
    have hfix := hsol.mono fun η h => by rw [old_coeff] at h; exact h
    obtain ⟨v, hv, hD, hvsol⟩ := mean_solves (cube_compact _) (coeff_cont b ω)
      (fiber_meas hw.joint _ _).stronglyMeasurable (fiber_meas (dw_meas b) _ _).stronglyMeasurable
      hu hd hF hfix
    exact ⟨v, hv, hD.trans he.symm.restrict, hvsol⟩

end SpontaneousStochasticity.BlockExpansion.Conditioning
