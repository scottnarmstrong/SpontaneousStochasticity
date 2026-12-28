module

public import SpontaneousStochasticity.Autocorr.PairIntegral
import SpontaneousStochasticity.Deductions.Compact.Dense
import SpontaneousStochasticity.Scalar.Variance
import all SpontaneousStochasticity.Autocorr.PairIntegral

/-! # The translated pair calculation for compactly supported continuous data -/

public section

namespace SpontaneousStochasticity.Deductions.Compact

open Homogenization MarkovProcess MarkovProcess.Semigroup MeasureTheory ProbabilityTheory
open Interfaces.Autocorr Interfaces.Invariance Scale
open Autocorr Scalar
open scoped NNReal

variable {d : ℕ} {Ω : Type*}

private abbrev PathPair (d : ℕ) := ContinuousPath (Vec d) × ContinuousPath (Vec d)

variable (L : Ω → Vec d → PathLaw d) (T : ℝ≥0)

private noncomputable def compactPairProduct
    (g : CompactlySupportedContinuousMap (Vec d) ℝ) (x : Vec d) (w : PathPair d) : ℝ :=
  g (x + w.1 T) * g (x + w.2 T)

private theorem measurable_compactPairProduct (g : CompactlySupportedContinuousMap (Vec d) ℝ) :
    Measurable (fun p : Vec d × PathPair d => compactPairProduct T g p.1 p.2) := by
  have ht := (ContinuousPath.continuous_eval (alpha := Vec d) T).measurable
  exact (g.continuous.measurable.comp (measurable_fst.add (ht.comp measurable_snd.fst))).mul
    (g.continuous.measurable.comp (measurable_fst.add (ht.comp measurable_snd.snd)))

private noncomputable def compactPairAverage
    (g : CompactlySupportedContinuousMap (Vec d) ℝ) (x : Vec d) (j : Ω) : ℝ :=
  ∫ w, compactPairProduct T g x w ∂pairLaw L j

private theorem measurable_compactPairAverage [MeasurableSpace Ω]
    (hL : Measurable (Function.uncurry L)) (g : CompactlySupportedContinuousMap (Vec d) ℝ) :
    Measurable (fun p : Vec d × Ω => compactPairAverage L T g p.1 p.2) := by
  let κ : Kernel (Vec d × Ω) (ContinuousPath (Vec d)) :=
    ⟨fun p => (L p.2 0).toMeasure,
      measurable_subtype_coe.comp (hL.comp (measurable_snd.prodMk measurable_const))⟩
  let : IsMarkovKernel κ :=
    ⟨fun p => inferInstanceAs (IsProbabilityMeasure (L p.2 0).toMeasure)⟩
  have hm : Measurable (fun p : (Vec d × Ω) × PathPair d => compactPairProduct T g p.1.1 p.2) :=
    (measurable_compactPairProduct T g).comp (measurable_fst.fst.prodMk measurable_snd)
  have hk (p : Vec d × Ω) : (κ ×ₖ κ) p = pairLaw L p.2 := Kernel.prod_apply κ κ p
  simpa only [compactPairAverage, ← hk] using
    (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ ×ₖ κ)).measurable

private theorem compactPairProduct_ae
    {g : CompactlySupportedContinuousMap (Vec d) ℝ}
    {f : ScalarL2 (Set.univ : Set (Vec d))} (hgf : (⇑g) =ᵐ[volume] f) (w : PathPair d) :
    (fun x => compactPairProduct T g x w) =ᵐ[volume] fun x => f (x + w.1 T) * f (x + w.2 T) := by
  filter_upwards [(measurePreserving_add_right volume (w.1 T)).quasiMeasurePreserving.ae hgf,
    (measurePreserving_add_right volume (w.2 T)).quasiMeasurePreserving.ae hgf] with x h₁ h₂
  exact congrArg₂ (· * ·) h₁ h₂

private theorem compactPairAverage_spatial
    {g : CompactlySupportedContinuousMap (Vec d) ℝ}
    {f : ScalarL2 (Set.univ : Set (Vec d))} (hgf : (⇑g) =ᵐ[volume] f) (j : Ω) :
    Integrable (fun x => compactPairAverage L T g x j) ∧
      (∫ x, ‖compactPairAverage L T g x j‖) ≤ ‖f‖ ^ 2 ∧
      (∫ x, compactPairAverage L T g x j) = autocorrConditionalPair L T f j := by
  let : IsProbabilityMeasure (pairLaw L j) :=
    inferInstanceAs (IsProbabilityMeasure ((L j 0).toMeasure.prod (L j 0).toMeasure))
  have hshift (w : PathPair d) := integrable_autocorr_shifted_product f (w.1 T) (w.2 T)
  have he (w : PathPair d) := compactPairProduct_ae T hgf w
  have hb (w : PathPair d) : (∫ x, ‖compactPairProduct T g x w‖) ≤ ‖f‖ ^ 2 :=
    (integral_congr_ae ((he w).mono fun _ hx => congrArg norm hx)).le.trans (hshift w).2
  have hm := measurable_compactPairProduct T g
  have hi : Integrable (fun p : Vec d × PathPair d => compactPairProduct T g p.1 p.2)
      (volume.prod (pairLaw L j)) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2
      ⟨.of_forall fun w => (hshift w).1.congr (he w).symm, ?_⟩
    refine (integrable_const (‖f‖ ^ 2)).mono'
      hm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable (.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hb w
  refine ⟨hi.integral_prod_left, ?_, ?_⟩
  · calc
      _ ≤ ∫ x : Vec d, (∫ w, ‖compactPairProduct T g x w‖ ∂pairLaw L j) :=
        integral_mono hi.integral_prod_left.norm hi.integral_norm_prod_left
          (fun _ => norm_integral_le_integral_norm _)
      _ = ∫ w, (∫ x, ‖compactPairProduct T g x w‖) ∂pairLaw L j :=
        integral_integral_swap hi.norm
      _ ≤ ∫ _w, ‖f‖ ^ 2 ∂pairLaw L j :=
        integral_mono hi.norm.integral_prod_right (integrable_const _) hb
      _ = _ := by simp
  · unfold compactPairAverage autocorrConditionalPair
    rw [integral_integral_swap hi]
    exact integral_congr_ae (.of_forall fun w =>
      (integral_congr_ae (he w)).trans (integral_autocorr_shifted_product f (w.1 T) (w.2 T)))

private noncomputable def compactMean (g : CompactlySupportedContinuousMap (Vec d) ℝ)
    (j : Ω) (x : Vec d) : ℝ :=
  ∫ w, g (w T) ∂(L j x).toMeasure

private theorem compactMean_sq_eq_pairAverage
    (g : CompactlySupportedContinuousMap (Vec d) ℝ) (j k : Ω) (x : Vec d)
    (h : (L j x).map (affinePullbackPath x 1 1) = L k 0) :
    compactMean L T g j x ^ 2 = compactPairAverage L T g x k := by
  have ht := (ContinuousPath.continuous_eval (alpha := Vec d) T).measurable
  have hm : Measurable (fun w : ContinuousPath (Vec d) => g (x + w T)) :=
    g.continuous.measurable.comp (measurable_const.add ht)
  have hc := continuous_affinePullbackPath x 1 1
  have hmapped : (L k 0).toMeasure = (L j x).toMeasure.map (affinePullbackPath x 1 1) := by
    rw [← h, ProbabilityMeasure.toMeasure_map]
  have he : (∫ w : ContinuousPath (Vec d), g (x + w T) ∂(L k 0).toMeasure) =
      compactMean L T g j x := by
    rw [hmapped, integral_map hc.measurable.aemeasurable hm.aestronglyMeasurable]
    apply integral_congr_ae
    exact .of_forall fun w => by simp [affinePullbackPath, add_comm x]
  rw [← he, sq]
  unfold compactPairAverage pairLaw compactPairProduct
  exact (integral_prod_mul _ _).symm

private theorem compact_pair_identity [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hL : Measurable (Function.uncurry L))
    (τ : Vec d → Ω → Ω) (hτ : ∀ x, MeasurePreserving (τ x) μ μ)
    (hcov : ∀ x, ∀ᵐ j ∂μ, (L j x).map (affinePullbackPath x 1 1) = L (τ x j) 0)
    (S : Ω → StronglyContinuousContractionSemigroup (ScalarL2 (Set.univ : Set (Vec d))))
    (hS : ∀ j, isWholeSpacePathSemigroup (L j) (S j))
    {f : ScalarL2 (Set.univ : Set (Vec d))} {g : CompactlySupportedContinuousMap (Vec d) ℝ}
    (hgf : (⇑g) =ᵐ[volume] f) :
    (∫ j, ‖S j T f‖ ^ 2 ∂μ) = ∫ j, autocorrConditionalPair L T f j ∂μ := by
  have he (j : Ω) : (fun x => S j T f x ^ 2) =ᵐ[volume] fun x => compactMean L T g j x ^ 2 :=
    ((hS j f).2 g g.continuous.measurable hgf T).mono fun _ hx => congrArg (· ^ 2) hx.2
  have henergy (j : Ω) : ‖S j T f‖ ^ 2 = ∫ x, compactMean L T g j x ^ 2 :=
    (scalar_integral_sq_eq _).symm.trans (integral_congr_ae (he j))
  let κ : Kernel (Ω × Vec d) (ContinuousPath (Vec d)) :=
    ⟨fun p => (L p.1 p.2).toMeasure, measurable_subtype_coe.comp hL⟩
  have hEval := g.continuous.measurable.comp (ContinuousPath.continuous_eval T).measurable
  have hm : Measurable (fun p : Ω × Vec d => compactMean L T g p.1 p.2) :=
    (hEval.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have hiM : Integrable (fun p : Ω × Vec d => compactMean L T g p.1 p.2 ^ 2) (μ.prod volume) := by
    refine (integrable_prod_iff (hm.pow_const 2).aestronglyMeasurable).2
      ⟨.of_forall fun j => ?_, ?_⟩
    · have hLp := (Lp.memLp (S j T f)).integrable_sq
      exact (hLp.mono_measure (le_of_eq Measure.restrict_univ.symm)).congr (he j)
    · simpa only [Real.norm_of_nonneg (sq_nonneg _), ← henergy] using
        integrable_autocorr_energy L T μ hL hS f
  have haM := measurable_compactPairAverage L T hL g
  have hsp j := compactPairAverage_spatial L T hgf j
  have hiA : Integrable (fun p : Vec d × Ω => compactPairAverage L T g p.1 p.2) (volume.prod μ) := by
    refine (integrable_prod_iff' haM.aestronglyMeasurable).2 ⟨.of_forall fun j => (hsp j).1, ?_⟩
    refine (integrable_const (‖f‖ ^ 2)).mono'
      haM.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable (.of_forall fun j => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (hsp j).2.1
  calc
    _ = ∫ j, (∫ x, compactMean L T g j x ^ 2) ∂μ := integral_congr_ae (.of_forall henergy)
    _ = ∫ x, ∫ j, compactMean L T g j x ^ 2 ∂μ := integral_integral_swap hiM
    _ = ∫ x, ∫ j, compactPairAverage L T g x j ∂μ := by
      refine integral_congr_ae (.of_forall fun x => ?_)
      calc
        _ = ∫ j, compactPairAverage L T g x (τ x j) ∂μ :=
          integral_congr_ae ((hcov x).mono fun j hj => compactMean_sq_eq_pairAverage L T g j _ x hj)
        _ = _ := by
          have h := integral_map (hτ x).measurable.aemeasurable
            ((haM.comp measurable_prodMk_left).aestronglyMeasurable :
              AEStronglyMeasurable (compactPairAverage L T g x) (μ.map (τ x)))
          rw [(hτ x).map_eq] at h
          exact h.symm
    _ = ∫ j, (∫ x, compactPairAverage L T g x j) ∂μ := integral_integral_swap hiA
    _ = _ := integral_congr_ae (.of_forall fun j => (hsp j).2.2)

/-- Translation covariance gives the annealed pair formula on continuous compact data.
Both sides extend continuously to the whole scalar space. -/
theorem pair_identity_of_covariance [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hL : Measurable (Function.uncurry L))
    (τ : Vec d → Ω → Ω) (hτ : ∀ x, MeasurePreserving (τ x) μ μ)
    (hcov : ∀ x, ∀ᵐ j ∂μ, (L j x).map (affinePullbackPath x 1 1) = L (τ x j) 0)
    (S : Ω → StronglyContinuousContractionSemigroup (ScalarL2 (Set.univ : Set (Vec d))))
    (hS : ∀ j, isWholeSpacePathSemigroup (L j) (S j))
    (f : ScalarL2 (Set.univ : Set (Vec d))) :
    Integrable (fun j => ‖S j T f‖ ^ 2) μ ∧ Integrable (autocorrConditionalPair L T f) μ ∧
      (∫ j, ‖S j T f‖ ^ 2 ∂μ) = ∫ j, autocorrConditionalPair L T f j ∂μ := by
  obtain ⟨hcontE, hcontC⟩ := autocorr_continuous_datum L T μ hL S hS
  obtain ⟨hpM, hpB⟩ := pairCorrelation_measurable_bound L T hL f
  refine ⟨integrable_autocorr_energy L T μ hL hS f,
    (integrable_const (‖f‖ ^ 2)).mono' hpM.aestronglyMeasurable (.of_forall hpB), ?_⟩
  have hclosed := isClosed_eq hcontE hcontC
  apply hclosed.closure_subset_iff.mpr ?_ (continuous_compact_data_dense d f)
  rintro u ⟨g, hgu⟩
  exact compact_pair_identity L T μ hL τ hτ hcov S hS hgu

end SpontaneousStochasticity.Deductions.Compact
