module

public import SpontaneousStochasticity.Statements.Defs.IsStrongMarkovPathFamily
public import MarkovProcess.Continuity.DenseTimeContinuousExtension
public import MarkovProcess.Path.Stopping
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # Restart at a deterministic time -/

public section

namespace SpontaneousStochasticity.Markov

open Filter Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction NNReal ProbabilityTheory Topology

private theorem markov_eval_past_measurable {d : ℕ} (t s : ℝ≥0) (hs : s ≤ t) :
    Measurable[ContinuousPath.canonicalFiltration t] (ContinuousPath.eval (alpha := Vec d) s) :=
  (ContinuousPath.measurable_coordinateProcess_canonicalFiltration s).mono
    (ContinuousPath.canonicalFiltration.mono hs) le_rfl

/-- The raw filtration is the pullback of Borel sets by stopping the path. -/
theorem markov_stoppedPath_comap {d : ℕ} (t : ℝ≥0) :
    MeasurableSpace.comap (ContinuousPath.stoppedPath (alpha := Vec d) t) inferInstance =
      ContinuousPath.canonicalFiltration t := by
  apply le_antisymm
  · apply Measurable.comap_le
    refine (ContinuousPath.measurableEmbedding_denseRestriction.measurable_comp_iff
      (f := ContinuousPath.stoppedPath t)).mp ?_
    refine @Measurable.of_eval (ContinuousPath (Vec d)) DenseTime (fun _ => Vec d)
      (ContinuousPath.canonicalFiltration t) _ _ fun r => ?_
    change Measurable[ContinuousPath.canonicalFiltration t]
      (ContinuousPath.eval (min (DenseTime.castOrderEmbedding r) t))
    exact markov_eval_past_measurable t _ (min_le_right _ _)
  · change (⨆ s : Iic t, MeasurableSpace.comap
          (ContinuousPath.coordinateProcess (alpha := Vec d) s.1) inferInstance) ≤ _
    refine iSup_le fun s => ?_
    have h := (ContinuousPath.continuous_eval (alpha := Vec d) s.1).measurable.comap_le
    refine le_trans ?_ (MeasurableSpace.comap_mono h)
    rw [MeasurableSpace.comap_comp]
    have hfun : ContinuousPath.eval (alpha := Vec d) s.1 ∘ ContinuousPath.stoppedPath t =
        ContinuousPath.coordinateProcess s.1 :=
      funext fun w => ContinuousPath.stoppedPath_apply_of_le t w s.1 s.2
    rw [hfun]

/-- View the weakly Borel path family as a Markov kernel in its starting point. -/
@[expose] noncomputable def selectedPathKernel {d : ℕ} (L : Vec d → PathLaw d)
    (hL : Measurable L) :
    Kernel (Vec d) (ContinuousPath (Vec d)) where
  toFun x := (L x).toMeasure
  measurable' := measurable_subtype_coe.comp hL

theorem selectedPathKernel_apply {d : ℕ} (L : Vec d → PathLaw d)
    (hL : Measurable L) (x : Vec d) :
    selectedPathKernel L hL x = (L x).toMeasure := rfl

instance selectedPathKernel_isMarkovKernel {d : ℕ} (L : Vec d → PathLaw d)
    (hL : Measurable L) :
    IsMarkovKernel (selectedPathKernel L hL) where
  isProbabilityMeasure x := by rw [selectedPathKernel_apply]; infer_instance

/-- Integrating a measurable past weight and a bounded measurable future-path
test against a restricted restart identity. -/
theorem integral_mul_of_deterministic_restart {d : ℕ}
    (Q : Kernel (Vec d) (ContinuousPath (Vec d))) [IsMarkovKernel Q]
    (x : Vec d) (t : ℝ≥0)
    (hR : ∀ A : Set (ContinuousPath (Vec d)),
      MeasurableSet[ContinuousPath.canonicalFiltration t] A →
        ((Q x).restrict A).map (ContinuousPath.shift t) =
          (Q.comap (ContinuousPath.eval t) (ContinuousPath.continuous_eval t).measurable) ∘ₘ
            (Q x).restrict A)
    (Xi F : ContinuousPath (Vec d) → ℝ)
    (hXi : Measurable[ContinuousPath.canonicalFiltration t] Xi)
    (hBX : Bornology.IsBounded (range Xi)) (hF : Measurable F) (hBF : Bornology.IsBounded (range F)) :
    (∫ w, Xi w * F (ContinuousPath.shift t w) ∂Q x) =
      ∫ w, Xi w * (∫ u, F u ∂Q (w t)) ∂Q x := by
  let μ := Q x
  let q := Q.comap (ContinuousPath.eval t) (ContinuousPath.continuous_eval t).measurable
  let Y := ContinuousPath.shift (alpha := Vec d) t
  let U (w : ContinuousPath (Vec d)) := ∫ u, F u ∂Q (w t)
  have hm := (ContinuousPath.canonicalFiltration (alpha := Vec d)).le t
  obtain ⟨B, hB⟩ := hBX.exists_norm_le
  obtain ⟨C, hC⟩ := hBF.exists_norm_le
  have hC' (w : ContinuousPath (Vec d)) : ‖F w‖ ≤ C := hC _ (mem_range_self w)
  have hU : StronglyMeasurable[ContinuousPath.canonicalFiltration t] U :=
    (hF.stronglyMeasurable.integral_kernel (κ := Q)).comp_measurable
      (markov_eval_past_measurable t t le_rfl)
  have hcond := StoppingTime.condExp_indicator_ae_eq_integral_kernel_of_restrict_map
    μ q Y (ContinuousPath.continuous_shift_fixed t).measurable hm univ MeasurableSet.univ
    (fun A hA => by simpa only [inter_univ] using hR A hA)
    F hF.stronglyMeasurable hU C hC'
  simp only [indicator_univ] at hcond
  have hY : Integrable (F ∘ Y) μ := Integrable.of_bound
    (hF.comp (ContinuousPath.continuous_shift_fixed t).measurable).aestronglyMeasurable
    C (ae_of_all _ fun w => hC' (Y w))
  have hXiB : Measurable Xi := hXi.mono hm le_rfl
  have hFY : Measurable (F ∘ Y) := hF.comp (ContinuousPath.measurable_shift_fixed t)
  have hprod : Integrable (Xi * (F ∘ Y)) μ := Integrable.of_bound
    (hXiB.mul hFY).aestronglyMeasurable (B * C) (ae_of_all _ fun w => by
        rw [Pi.mul_apply, norm_mul]
        exact mul_le_mul (hB _ (mem_range_self w)) (hC' (Y w)) (norm_nonneg _) (by
          exact (norm_nonneg _).trans (hB _ (mem_range_self w))))
  have hpull := condExp_mul_of_stronglyMeasurable_left
    (μ := μ) hXi.stronglyMeasurable hprod hY
  calc
    _ = ∫ w, μ[Xi * (F ∘ Y) | ContinuousPath.canonicalFiltration t] w ∂μ := (integral_condExp hm).symm
    _ = ∫ w, Xi w * μ[F ∘ Y | ContinuousPath.canonicalFiltration t] w ∂μ := integral_congr_ae hpull
    _ = _ := integral_congr_ae (hcond.mono fun w hw => congrArg (Xi w * ·) hw)

/-- A strong Markov path family restarts at deterministic times on every raw past event. -/
theorem deterministic_restart_of_isStrongMarkovPathFamily {d : ℕ} {L : Vec d → PathLaw d}
    {K : SubMarkovKernelSemigroup (Vec d)} (hM : IsStrongMarkovPathFamily L K)
    (x : Vec d) (t : ℝ≥0) (A : Set (ContinuousPath (Vec d)))
    (hA : MeasurableSet[ContinuousPath.canonicalFiltration t] A) :
    (((L x).toMeasure).restrict A).map (ContinuousPath.shift t) =
      (selectedPathKernel L hM.1).comap (ContinuousPath.eval t)
        (ContinuousPath.continuous_eval t).measurable ∘ₘ ((L x).toMeasure).restrict A := by
  have hA' : MeasurableSet[(isStoppingTime_const
      (ContinuousPath.canonicalFiltration (alpha := Vec d)) t).measurableSpace] A := by
    rw [IsStoppingTime.measurableSpace_const]
    exact hA
  have h := hM.2.2.2.2 x _ (isStoppingTime_const ContinuousPath.canonicalFiltration t) A hA'
  simp only [WithTop.coe_lt_top, ofPred_true, inter_univ, WithTop.untopD_coe] at h
  exact h

/-- Equality on products of bounded continuous stopped-past and future-path tests
gives the restricted deterministic restart identity on the raw filtration. -/
theorem restart_of_stoppedPath_tests {d : ℕ}
    (Q : Kernel (Vec d) (ContinuousPath (Vec d))) [IsMarkovKernel Q]
    (x : Vec d) (t : ℝ≥0)
    (htest : ∀ Xi F : ContinuousPath (Vec d) →ᵇ ℝ,
      (∫ w, Xi (ContinuousPath.stoppedPath t w) * F (ContinuousPath.shift t w) ∂Q x) =
        ∫ w, Xi (ContinuousPath.stoppedPath t w) * (∫ u, F u ∂Q (w t)) ∂Q x)
    (A : Set (ContinuousPath (Vec d)))
    (hA : MeasurableSet[ContinuousPath.canonicalFiltration t] A) :
    ((Q x).restrict A).map (ContinuousPath.shift t) =
      (Q.comap (ContinuousPath.eval t) (ContinuousPath.continuous_eval t).measurable) ∘ₘ
        (Q x).restrict A := by
  classical
  let S := ContinuousPath.stoppedPath (alpha := Vec d) t
  let Y := ContinuousPath.shift (alpha := Vec d) t
  let q := Q.comap (ContinuousPath.eval t) (ContinuousPath.continuous_eval t).measurable
  let μ := Q x
  have hS : Measurable S := ContinuousPath.measurable_stoppedPath_operator t
  have hY : Measurable Y := ContinuousPath.measurable_shift_fixed t
  let lhs := μ.map (fun w => (S w, Y w))
  let rhs := (μ ⊗ₘ q).map (fun p => (S p.1, p.2))
  have hlhs : IsFiniteMeasure lhs := Measure.isFiniteMeasure_map _ _
  have hrhs : IsFiniteMeasure rhs := Measure.isFiniteMeasure_map _ _
  have hjoint : lhs = rhs := by
    apply Measure.ext_of_integral_mul_boundedContinuousFunction
    intro Xi F
    have hg : StronglyMeasurable (fun p : ContinuousPath (Vec d) × ContinuousPath (Vec d) =>
        Xi p.1 * F p.2) :=
      (Xi.continuous.measurable.comp measurable_fst |>.mul
        (F.continuous.measurable.comp measurable_snd)).stronglyMeasurable
    have hk : Integrable (fun p : ContinuousPath (Vec d) × ContinuousPath (Vec d) =>
        Xi (S p.1) * F p.2) (μ ⊗ₘ q) := Integrable.of_bound
      (hg.comp_measurable ((hS.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
      (‖Xi‖ * ‖F‖) (ae_of_all _ fun p => by
        rw [norm_mul]
        exact mul_le_mul (Xi.norm_coe_le_norm _) (F.norm_coe_le_norm _)
          (norm_nonneg _) (norm_nonneg _))
    change (∫ p, Xi p.1 * F p.2 ∂μ.map (fun w => (S w, Y w))) =
      ∫ p, Xi p.1 * F p.2 ∂(μ ⊗ₘ q).map (fun p => (S p.1, p.2))
    have hmap : Measurable (fun p : ContinuousPath (Vec d) × ContinuousPath (Vec d) =>
        (S p.1, p.2)) := (hS.comp measurable_fst).prodMk measurable_snd
    rw [integral_map (hS.prodMk hY).aemeasurable hg.aestronglyMeasurable,
      integral_map hmap.aemeasurable hg.aestronglyMeasurable, Measure.integral_compProd hk]
    simp only [integral_const_mul, q, Kernel.comap_apply, ContinuousPath.eval_apply]
    exact htest Xi F
  rw [← markov_stoppedPath_comap t] at hA
  obtain ⟨D, hD, hDA⟩ := hA
  have hAm : MeasurableSet A := hDA ▸ hS hD
  ext B hB
  have hDB := hD.prod hB
  have h := congrArg (fun m : Measure (ContinuousPath (Vec d) × ContinuousPath (Vec d)) =>
    m (D ×ˢ B)) hjoint
  change μ.map (fun w => (S w, Y w)) (D ×ˢ B) =
    (μ ⊗ₘ q).map (fun p => (S p.1, p.2)) (D ×ˢ B) at h
  have hmap : Measurable (fun p : ContinuousPath (Vec d) × ContinuousPath (Vec d) =>
      (S p.1, p.2)) := (hS.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_apply (hS.prodMk hY) hDB, Measure.map_apply hmap hDB] at h
  change μ (S ⁻¹' D ∩ Y ⁻¹' B) = (μ ⊗ₘ q) ((S ⁻¹' D) ×ˢ B) at h
  change S ⁻¹' D = A at hDA
  rw [hDA, Measure.compProd_apply (hAm.prod hB)] at h
  change ((μ.restrict A).map Y) B = (μ.restrict A).bind q B
  rw [Measure.map_apply hY hB, Measure.restrict_apply (hY hB),
    Measure.bind_apply hB q.aemeasurable, inter_comm]
  rw [h]
  have hfun : (fun w => q w (Prod.mk w ⁻¹' (A ×ˢ B))) = A.indicator (fun w => q w B) := by
    funext w
    by_cases hw : w ∈ A
    · rw [mk_preimage_prod_right hw, indicator_of_mem hw]
    · rw [mk_preimage_prod_right_eq_empty hw, measure_empty, indicator_of_notMem hw]
  rw [hfun, lintegral_indicator hAm]

end SpontaneousStochasticity.Markov
