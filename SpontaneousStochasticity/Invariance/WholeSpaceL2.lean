module

public import SpontaneousStochasticity.Interfaces.Invariance
public import SpontaneousStochasticity.Statements.Defs.IsStrongMarkovPathFamily
public import MarkovProcess.Kernel.Operator
import MarkovProcess.Path.ExitTime
import Mathlib.MeasureTheory.Function.L2Space
import SpontaneousStochasticity.Invariance.Exhaustion
import MarkovProcess.Kernel.OperatorSemigroup
import MarkovProcess.Semigroup.OrbitContinuity
import MarkovProcess.Semigroup.PositiveShift
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The whole-space real L² realization of the path transitions -/

public section

namespace SpontaneousStochasticity.Invariance

open Filter Homogenization MarkovProcess MarkovProcess.Semigroup MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace Topology

variable {d : ℕ}

private noncomputable abbrev wholeVolume (d : ℕ) :=
  (volume : Measure (Vec d)).restrict univ

private noncomputable abbrev WholeL2 (d : ℕ) := Lp ℝ 2 (wholeVolume d)

private theorem diss_whole_volume_eq (d : ℕ) : wholeVolume d = volume := Measure.restrict_univ

private local instance diss_twoFact : Fact (1 ≤ (2 : ℝ≥0)) := ⟨by norm_num⟩

private noncomputable abbrev wholeOperator (K : SubMarkovKernelSemigroup (Vec d))
    (hμ : K.IsSubInvariant (wholeVolume d)) : ℝ≥0 → WholeL2 d →L[ℝ] WholeL2 d :=
  K.operatorFinite (wholeVolume d) hμ 2

private theorem diss_whole_operator_rep {L : Vec d → PathLaw d}
    {K : SubMarkovKernelSemigroup (Vec d)} (hK : IsStrongMarkovPathFamily L K)
    (hμ : K.IsSubInvariant (wholeVolume d)) (t : ℝ≥0) (f : WholeL2 d)
    (g : Vec d → ℝ) (hg : Measurable g) (hgf : g =ᵐ[wholeVolume d] f) :
    ∀ᵐ x ∂wholeVolume d, Integrable (fun w : ContinuousPath (Vec d) => g (w t)) (L x).toMeasure ∧
      wholeOperator K hμ t f x = ∫ w, g (w t) ∂(L x).toMeasure := by
  let : IsFiniteKernel (K t) := (K.isSubMarkovKernel t).isFiniteKernel
  have hMem : MemLp g 2 (K t ∘ₘ wholeVolume d) :=
    ((Lp.memLp f).ae_eq hgf.symm).mono_measure (hμ t)
  have hFib := Measure.ae_integrable_of_integrable_comp
    (hMem.integrable_norm_pow (p := 2) (by decide))
  have hRep := K.isAssociatedFinite_operatorFinite (wholeVolume d) hμ 2 t f
  have heq := kernelIntegral_congr_ae (hμ t) hgf.symm
  filter_upwards [hFib, hRep, heq] with x hx hRepX heqX
  have hi : Integrable g (K t x) :=
    ((integrable_norm_rpow_iff hg.aestronglyMeasurable (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).mp (by
        rw [show (2 : ℝ≥0∞).toReal = (↑(2 : ℕ) : ℝ) by norm_num]
        simpa only [Real.rpow_natCast] using hx)).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hEval := (ContinuousPath.continuous_eval (alpha := Vec d) t).measurable
  have hm := hK.2.2.2.1 t x
  rw [← hm] at hi
  refine ⟨hi.comp_measurable hEval, hRepX.trans (heqX.trans ?_)⟩
  rw [kernelIntegral, ← hm]
  exact integral_map hEval.aemeasurable hg.aestronglyMeasurable

private theorem diss_whole_operator_compact_limit {L : Vec d → PathLaw d}
    {K : SubMarkovKernelSemigroup (Vec d)} (hK : IsStrongMarkovPathFamily L K)
    (hμ : K.IsSubInvariant (wholeVolume d)) (u : WholeL2 d)
    (a : Vec d →ᵇ ℝ) (ha : HasCompactSupport a) (hu : (a : Vec d → ℝ) =ᵐ[wholeVolume d] u) :
    Tendsto (fun t => wholeOperator K hμ t u) (𝓝 0) (𝓝 u) := by
  let T := wholeOperator K hμ
  let S (t : ℝ≥0) (x : Vec d) := pathTransition L ⊤ t a x
    (integrable_dissipation_path_transition L ⊤ t a x)
  have hS (x : Vec d) : Continuous (fun t => S t x) :=
    continuous_dissipation_path_transition L ⊤ a (subset_univ _) x (ae_of_all _ fun _ => mem_univ _)
  have hi (t : ℝ≥0) : inner ℝ (T t u) u = ∫ x, a x * S t x ∂wholeVolume d := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu, diss_whole_operator_rep hK hμ t u a a.continuous.measurable hu]
      with x hx hT
    change inner ℝ (T t u x) (u x) = _
    rw [Real.inner_apply, ← hx, hT.2, mul_comm]
    change _ = a x * pathTransition L ⊤ t a x _
    rw [diss_path_transition_top]
  have hPair : Continuous (fun t => ∫ x, a x * S t x ∂wholeVolume d) := by
    apply continuous_of_dominated (bound := fun x => ‖a x‖ * ‖a‖)
    · intro t
      exact (a.continuous.measurable.mul
        ((measurable_dissipation_path_transition L hK.1 ⊤ a).comp
          (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    · intro t
      refine ae_of_all _ fun x => ?_
      change ‖a x * S t x‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_dissipation_path_transition_le L ⊤ t a x) (norm_nonneg _)
    · exact (a.continuous.integrable_of_hasCompactSupport ha).norm.mul_const _
    · exact ae_of_all _ fun x => continuous_const.mul (hS x)
  have hAtZero : (∫ x, a x * S 0 x ∂wholeVolume d) = ‖u‖ ^ 2 := by
    have hT0 : T 0 = ContinuousLinearMap.id ℝ (WholeL2 d) :=
      K.operatorFinite_zero (wholeVolume d) hμ 2
    rw [← hi, hT0, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  have hp : Tendsto (fun t => inner ℝ (T t u) u) (𝓝 0) (𝓝 (‖u‖ ^ 2)) := by
    simp_rw [hi]
    rw [← hAtZero]
    exact hPair.continuousAt
  have hSmall : Tendsto (fun t => 2 * ‖u‖ ^ 2 - 2 * inner ℝ (T t u) u) (𝓝 0) (𝓝 0) := by
    have hz : (2 * ‖u‖ ^ 2 - 2 * ‖u‖ ^ 2 : ℝ) = 0 := sub_self _
    rw [← hz]
    exact (tendsto_const_nhds (x := 2 * ‖u‖ ^ 2)).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hp)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_zero_of_nonneg_sq_le (fun _ => norm_nonneg _) (fun t => ?_) hSmall
  have hT : ‖T t‖ ≤ 1 := K.norm_operatorFinite_le (wholeVolume d) hμ 2 t
  have hnorm : ‖T t u‖ ≤ ‖u‖ :=
    ((T t).le_opNorm u).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hT (norm_nonneg u))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [norm_sub_sq_real]
  linarith only [hsq]

private theorem diss_whole_operator_limit {L : Vec d → PathLaw d}
    {K : SubMarkovKernelSemigroup (Vec d)} (hK : IsStrongMarkovPathFamily L K)
    (hμ : K.IsSubInvariant (wholeVolume d)) (f : WholeL2 d) :
    Tendsto (fun t => wholeOperator K hμ t f) (𝓝 0) (𝓝 f) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / 4 := by positivity
  obtain ⟨g, hgSupp, hclose, hgCont, hgMem⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (ne_of_gt (ENNReal.ofReal_pos.mpr hδ))
  let a := (⟨⟨g, hgCont⟩, hgSupp⟩ : CompactlySupportedContinuousMap (Vec d) ℝ).toBoundedContinuousFunction
  let u := hgMem.toLp g
  have hd : dist f u ≤ ε / 4 := by
    rw [dist_eq_norm, Lp.norm_def,
      eLpNorm_congr_ae ((Lp.coeFn_sub f u).trans (Filter.EventuallyEq.rfl.sub hgMem.coeFn_toLp))]
    exact ENNReal.toReal_le_of_le_ofReal hδ.le hclose
  have hu := diss_whole_operator_compact_limit hK hμ u a hgSupp hgMem.coeFn_toLp.symm
  filter_upwards [Metric.tendsto_nhds.mp hu (ε / 4) hδ] with t ht
  let T := wholeOperator K hμ t
  have hT : dist (T f) (T u) ≤ dist f u := by
    refine (T.dist_le_opNorm f u).trans ?_
    have hnorm : ‖T‖ ≤ 1 := K.norm_operatorFinite_le (wholeVolume d) hμ 2 t
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hnorm (dist_nonneg (x := f) (y := u))
  calc
    dist (T f) f ≤ dist (T f) (T u) + dist (T u) u + dist u f := dist_triangle4 _ _ _ _
    _ < ε := by rw [dist_comm u f]; linarith only [hT, hd, ht, hε]

/-- Path transitions of a conservative strong Markov family with a subinvariant Lebesgue
measure have a unique strongly continuous contraction realization on whole-space L². -/
theorem diss_whole_space_path_semigroup_of_subinvariant {L : Vec d → PathLaw d}
    {K : SubMarkovKernelSemigroup (Vec d)} (hK : IsStrongMarkovPathFamily L K)
    (hVol : K.IsSubInvariant (volume : Measure (Vec d))) :
    ∃! S, Interfaces.Invariance.isWholeSpacePathSemigroup L S := by
  have hμ : K.IsSubInvariant (wholeVolume d) := diss_whole_volume_eq d ▸ hVol
  let T := wholeOperator K hμ
  let S := StronglyContinuousContractionSemigroup.ofTendstoZero T
    (K.operatorFinite_zero (wholeVolume d) hμ 2)
    (K.operatorFinite_add (wholeVolume d) hμ 2)
    (K.norm_operatorFinite_le (wholeVolume d) hμ 2)
    (diss_whole_operator_limit hK hμ)
  have hS : Interfaces.Invariance.isWholeSpacePathSemigroup L S := by
    intro f
    refine ⟨?_, ?_⟩
    · intro t
      have hh := diss_whole_operator_rep hK hμ t f f (Lp.stronglyMeasurable f).measurable
        Filter.EventuallyEq.rfl
      have hsurv : {w : ContinuousPath (Vec d) |
          (t : ℝ≥0∞) < ContinuousPath.exitTime (univ : Set (Vec d)) w} = univ := by
        apply eq_univ_of_forall
        intro w
        rw [mem_ofPred_eq, (ContinuousPath.exitTime_eq_top_iff _ _).mpr (fun _ => mem_univ _)]
        exact ENNReal.coe_lt_top
      filter_upwards [hh] with x hx
      have he : (L x).toMeasure.restrict {w : ContinuousPath (Vec d) |
          (t : ℝ≥0∞) < ContinuousPath.exitTime (univ : Set (Vec d)) w} = (L x).toMeasure := by
        rw [hsurv, Measure.restrict_univ]
      have hif : Integrable (fun w : ContinuousPath (Vec d) => (univ : Set (Vec d)).indicator f (w t))
          ((L x).toMeasure.restrict {w : ContinuousPath (Vec d) |
            (t : ℝ≥0∞) < ContinuousPath.exitTime (univ : Set (Vec d)) w}) := by
        simpa only [he, indicator_univ] using hx.1
      refine ⟨hif, ?_⟩
      change T t f x = ∫ w : ContinuousPath (Vec d), (univ : Set (Vec d)).indicator f (w t) ∂
        (L x).toMeasure.restrict {w | (t : ℝ≥0∞) < ContinuousPath.exitTime (univ : Set (Vec d)) w}
      simpa only [he, indicator_univ] using hx.2
    · intro g hg hgf t
      have hgf' : g =ᵐ[wholeVolume d] f := by
        rw [diss_whole_volume_eq]
        exact hgf
      have hh := diss_whole_operator_rep hK hμ t f g hg hgf'
      change ∀ᵐ x ∂volume, Integrable (fun w : ContinuousPath (Vec d) => g (w t)) (L x).toMeasure ∧
        T t f x = ∫ w, g (w t) ∂(L x).toMeasure
      rw [← diss_whole_volume_eq d]
      exact hh
  refine ⟨S, hS, fun U hU => ?_⟩
  apply StronglyContinuousContractionSemigroup.ext
  intro t
  ext f
  have hleft := (hU f).2 f (Lp.stronglyMeasurable f).measurable Filter.EventuallyEq.rfl t
  have hright := (hS f).2 f (Lp.stronglyMeasurable f).measurable Filter.EventuallyEq.rfl t
  have hEq : ∀ᵐ x ∂volume, U t f x = S t f x :=
    (hleft.and hright).mono fun _ h => h.1.2.trans h.2.2.symm
  change ∀ᵐ x ∂wholeVolume d, U t f x = S t f x
  exact hEq.filter_mono (le_of_eq (congrArg ae (diss_whole_volume_eq d)))

end SpontaneousStochasticity.Invariance
