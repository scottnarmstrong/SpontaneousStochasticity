module

public import SpontaneousStochasticity.Autocorr.Correlation
public import SpontaneousStochasticity.Scale.Path
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-! # The spatial integral of the conditional pair

The product is formed at the fixed sample. Spatial Fubini uses the uniform
Cauchy–Schwarz bound for every pair of path endpoints.
-/

public section

namespace SpontaneousStochasticity.Autocorr

open Homogenization MarkovProcess MarkovProcess.Semigroup MeasureTheory ProbabilityTheory
open Interfaces.Autocorr Interfaces.Invariance Scale
open scoped NNReal

variable {d : ℕ} {Ω : Type*}

private noncomputable abbrev ScalarL2 (d : ℕ) := Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))
private abbrev Paths (d : ℕ) := ContinuousPath (Vec d)

variable (L : Ω → Vec d → PathLaw d) (T : ℝ≥0)

private noncomputable def pairProduct (f : ScalarL2 d) (x : Vec d)
    (w : Paths d × Paths d) : ℝ :=
  f (x + w.1 T) * f (x + w.2 T)

private theorem measurable_pairProduct (f : ScalarL2 d) :
    Measurable (fun p : Vec d × (Paths d × Paths d) => pairProduct T f p.1 p.2) := by
  have hf := (Lp.stronglyMeasurable f).measurable
  have ht : Measurable (fun w : Paths d => w T) :=
    (ContinuousPath.continuous_eval T).measurable
  exact (hf.comp (measurable_fst.add (ht.comp measurable_snd.fst))).mul
    (hf.comp (measurable_fst.add (ht.comp measurable_snd.snd)))

private noncomputable def pairLaw (j : Ω) : Measure (Paths d × Paths d) :=
  (L j 0).toMeasure.prod (L j 0).toMeasure

private noncomputable def pairAverage (f : ScalarL2 d) (x : Vec d) (j : Ω) : ℝ :=
  ∫ w, pairProduct T f x w ∂pairLaw L j

/-- Expectation of the autocorrelation under two independent draws in one sample. -/
@[expose] noncomputable def autocorrConditionalPair
    (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))) (j : Ω) : ℝ :=
  let law := (L j 0).toMeasure
  ∫ w : ContinuousPath (Vec d) × ContinuousPath (Vec d),
    scalarAutocorrelation f (w.1 T - w.2 T) ∂(law.prod law)

private theorem pairCorrelation_measurable_bound [MeasurableSpace Ω]
    (hL : Measurable (Function.uncurry L)) (f : ScalarL2 d) :
    Measurable (autocorrConditionalPair L T f) ∧ ∀ j, ‖autocorrConditionalPair L T f j‖ ≤ ‖f‖ ^ 2 := by
  let κ : Kernel Ω (Paths d) :=
    ⟨fun j => (L j 0).toMeasure,
      measurable_subtype_coe.comp (hL.comp (measurable_id.prodMk measurable_const))⟩
  let : IsMarkovKernel κ := ⟨fun j => inferInstanceAs (IsProbabilityMeasure (L j 0).toMeasure)⟩
  have ht : Measurable (fun w : Paths d => w T) :=
    (ContinuousPath.continuous_eval T).measurable
  have hC : Measurable (fun w : Paths d × Paths d => scalarAutocorrelation f (w.1 T - w.2 T)) :=
    (measurable_scalarAutocorrelation f).comp ((ht.comp measurable_fst).sub (ht.comp measurable_snd))
  have hk (j : Ω) : (κ ×ₖ κ) j = pairLaw L j := Kernel.prod_apply κ κ j
  refine ⟨?_, fun j => ?_⟩
  · have hm := (hC.stronglyMeasurable.integral_kernel (κ := κ ×ₖ κ)).measurable
    simp_rw [hk] at hm
    exact hm
  · change ‖∫ w : Paths d × Paths d, scalarAutocorrelation f (w.1 T - w.2 T)
        ∂((L j 0).toMeasure.prod (L j 0).toMeasure)‖ ≤ _
    exact (norm_integral_le_of_norm_le_const
      (ae_of_all _ fun w => by simpa only [Real.norm_eq_abs] using
        scalarAutocorrelation_abs_le f (w.1 T - w.2 T))).trans_eq (by simp)

private theorem pairAverage_measurable [MeasurableSpace Ω] (hL : Measurable (Function.uncurry L)) (f : ScalarL2 d) :
    Measurable (fun p : Vec d × Ω => pairAverage L T f p.1 p.2) := by
  let κ : Kernel (Vec d × Ω) (Paths d) :=
    ⟨fun p => (L p.2 0).toMeasure,
      measurable_subtype_coe.comp (hL.comp (measurable_snd.prodMk measurable_const))⟩
  let : IsMarkovKernel κ :=
    ⟨fun p => inferInstanceAs (IsProbabilityMeasure (L p.2 0).toMeasure)⟩
  have hm : Measurable (fun p : (Vec d × Ω) × (Paths d × Paths d) =>
      pairProduct T f p.1.1 p.2) :=
    (measurable_pairProduct T f).comp (measurable_fst.fst.prodMk measurable_snd)
  have hk (p : Vec d × Ω) : (κ ×ₖ κ) p = pairLaw L p.2 := Kernel.prod_apply κ κ p
  simpa only [pairAverage, ← hk] using
    (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ ×ₖ κ)).measurable

private theorem integrable_pairProduct_prod (f : ScalarL2 d) (j : Ω) :
    Integrable (fun p : Vec d × (Paths d × Paths d) => pairProduct T f p.1 p.2)
      (volume.prod (pairLaw L j)) := by
  let : IsProbabilityMeasure (pairLaw L j) :=
    inferInstanceAs (IsProbabilityMeasure ((L j 0).toMeasure.prod (L j 0).toMeasure))
  have hm := measurable_pairProduct T f
  refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨ae_of_all _ fun w => ?_, ?_⟩
  · exact (integrable_autocorr_shifted_product f (w.1 T) (w.2 T)).1
  · refine (integrable_const (‖f‖ ^ 2)).mono'
      (hm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable) (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (integrable_autocorr_shifted_product f (w.1 T) (w.2 T)).2

private theorem pairAverage_integrable_bound (f : ScalarL2 d) (j : Ω) :
    Integrable (fun x => pairAverage L T f x j) ∧
      (∫ x, ‖pairAverage L T f x j‖) ≤ ‖f‖ ^ 2 := by
  let : IsProbabilityMeasure (pairLaw L j) :=
    inferInstanceAs (IsProbabilityMeasure ((L j 0).toMeasure.prod (L j 0).toMeasure))
  have hi := integrable_pairProduct_prod L T f j
  refine ⟨hi.integral_prod_left, ?_⟩
  calc
    _ ≤ ∫ x : Vec d, (∫ w, ‖pairProduct T f x w‖ ∂pairLaw L j) :=
      integral_mono hi.integral_prod_left.norm hi.integral_norm_prod_left
        (fun _ => norm_integral_le_integral_norm _)
    _ = ∫ w, (∫ x, ‖pairProduct T f x w‖) ∂pairLaw L j :=
      integral_integral_swap hi.norm
    _ ≤ ∫ _w : Paths d × Paths d, ‖f‖ ^ 2 ∂pairLaw L j :=
      integral_mono hi.norm.integral_prod_right (integrable_const _)
        (fun w => (integrable_autocorr_shifted_product f (w.1 T) (w.2 T)).2)
    _ = _ := by simp

private theorem integral_pairAverage (f : ScalarL2 d) (j : Ω) :
    (∫ x, pairAverage L T f x j) = autocorrConditionalPair L T f j := by
  let : IsProbabilityMeasure (pairLaw L j) :=
    inferInstanceAs (IsProbabilityMeasure ((L j 0).toMeasure.prod (L j 0).toMeasure))
  unfold pairAverage autocorrConditionalPair
  rw [integral_integral_swap (integrable_pairProduct_prod L T f j)]
  exact integral_congr_ae (ae_of_all _ fun w => integral_autocorr_shifted_product f (w.1 T) (w.2 T))

private noncomputable def scalarMean (f : ScalarL2 d) (j : Ω) (x : Vec d) : ℝ :=
  ∫ w : Paths d, f (w T) ∂(L j x).toMeasure

private theorem scalarMean_measurable [MeasurableSpace Ω] (hL : Measurable (Function.uncurry L)) (f : ScalarL2 d) :
    Measurable (Function.uncurry (scalarMean L T f)) := by
  let κ : Kernel (Ω × Vec d) (Paths d) :=
    ⟨fun p => (L p.1 p.2).toMeasure, measurable_subtype_coe.comp hL⟩
  have ht : Measurable (fun w : Paths d => w T) :=
    (ContinuousPath.continuous_eval T).measurable
  exact (((Lp.stronglyMeasurable f).measurable.comp ht).stronglyMeasurable.integral_kernel
    (κ := κ)).measurable

private theorem energy_eq_integral_mean_sq {S : Ω → StronglyContinuousContractionSemigroup (ScalarL2 d)}
    (hS : ∀ j, isWholeSpacePathSemigroup (L j) (S j)) (f : ScalarL2 d) (j : Ω) :
    ‖S j T f‖ ^ 2 = ∫ x, scalarMean L T f j x ^ 2 := by
  have he := ((hS j f).2 f (Lp.stronglyMeasurable f).measurable
    (Filter.EventuallyEq.rfl : (f : Vec d → ℝ) =ᵐ[volume] f) T).mono fun _ hx => hx.2
  calc
    _ = inner ℝ (S j T f) (S j T f) := (real_inner_self_eq_norm_sq _).symm
    _ = ∫ x, (S j T f x) ^ 2 ∂volume.restrict Set.univ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by simp only [Real.inner_apply, sq]
    _ = ∫ x, (S j T f x) ^ 2 :=
      congrArg (fun μ => ∫ x, (S j T f x) ^ 2 ∂μ) Measure.restrict_univ
    _ = _ := integral_congr_ae (he.mono fun _ hx => congrArg (fun r : ℝ => r ^ 2) hx)

private theorem integrable_autocorr_energy [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hL : Measurable (Function.uncurry L))
    {S : Ω → StronglyContinuousContractionSemigroup (ScalarL2 d)}
    (hS : ∀ j, isWholeSpacePathSemigroup (L j) (S j)) (f : ScalarL2 d) :
    Integrable (fun j => ‖S j T f‖ ^ 2) μ := by
  have hm := scalarMean_measurable L T hL f
  have he (j : Ω) := energy_eq_integral_mean_sq L T hS f j
  have hm2 := hm.pow_const (2 : ℕ)
  have heM : Measurable (fun j => ‖S j T f‖ ^ 2) := by
    simpa only [he, Function.uncurry_apply_pair] using
      hm2.stronglyMeasurable.integral_prod_right'.measurable
  have hb (j : Ω) : ‖S j T f‖ ^ 2 ≤ ‖f‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((S j).norm_apply_le T f) _
  exact (integrable_const (‖f‖ ^ 2 : ℝ)).mono' heM.aestronglyMeasurable
    (ae_of_all μ fun j => by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hb j)

/-- The conditional square at a translated start is the shifted pair average at zero. -/
private theorem scalarMean_sq_eq_pairAverage (f : ScalarL2 d) (j k : Ω) (x : Vec d)
    (h : (L j x).map (affinePullbackPath x 1 1) = L k 0) :
    scalarMean L T f j x ^ 2 = pairAverage L T f x k := by
  have ht : Measurable (fun w : Paths d => w T) :=
    (ContinuousPath.continuous_eval T).measurable
  have hm : Measurable (fun w : Paths d => f (x + w T)) :=
    (Lp.stronglyMeasurable f).measurable.comp (measurable_const.add ht)
  have hc := continuous_affinePullbackPath x 1 1
  have hmapped : (L k 0).toMeasure = (L j x).toMeasure.map (affinePullbackPath x 1 1) := by
    rw [← h, ProbabilityMeasure.toMeasure_map]
  have he : (∫ w : Paths d, f (x + w T) ∂(L k 0).toMeasure) = scalarMean L T f j x := by
    rw [hmapped, integral_map hc.measurable.aemeasurable hm.aestronglyMeasurable]
    apply integral_congr_ae
    exact ae_of_all _ fun w => by simp [affinePullbackPath, add_comm x]
  rw [← he, sq]
  unfold pairAverage pairLaw pairProduct
  exact (integral_prod_mul _ _).symm

/-- Spatial Fubini and stationarity of the sample identify the annealed scalar energy
with the integral of the correlation under the conditional path pair. -/
theorem autocorr_pair_integral [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hL : Measurable (Function.uncurry L)) (τ : Vec d → Ω → Ω)
    (hτ : ∀ x, MeasurePreserving (τ x) μ μ)
    (hcov : ∀ x, ∀ᵐ j ∂μ, (L j x).map (affinePullbackPath x 1 1) = L (τ x j) 0)
    (S : Ω → StronglyContinuousContractionSemigroup
      (Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))))
    (hS : ∀ j, isWholeSpacePathSemigroup (L j) (S j))
    (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))) :
    Integrable (fun j => ‖S j T f‖ ^ 2) μ ∧ Integrable (autocorrConditionalPair L T f) μ ∧
      (∫ j, ‖S j T f‖ ^ 2 ∂μ) = ∫ j, autocorrConditionalPair L T f j ∂μ := by
  have hm := scalarMean_measurable L T hL f
  have he (j : Ω) := energy_eq_integral_mean_sq L T hS f j
  have hm2 := hm.pow_const (2 : ℕ)
  have hiE := integrable_autocorr_energy L T μ hL hS f
  obtain ⟨hpM, hpB⟩ := pairCorrelation_measurable_bound L T hL f
  have hiC := (integrable_const (‖f‖ ^ 2 : ℝ)).mono' hpM.aestronglyMeasurable (ae_of_all μ hpB)
  have hiSq (j : Ω) : Integrable (fun x => scalarMean L T f j x ^ 2) := by
    have hj : MemLp (fun x => scalarMean L T f j x) 2 volume := by
      have hf : MemLp (S j T f) 2 (volume.restrict Set.univ) := Lp.memLp _
      have hm' : MemLp (S j T f) 2 volume :=
        hf.mono_measure (le_of_eq Measure.restrict_univ.symm)
      exact (memLp_congr_ae (((hS j f).2 f (Lp.stronglyMeasurable f).measurable
        Filter.EventuallyEq.rfl T).mono fun _ hx => hx.2)).1 hm'
    exact (memLp_two_iff_integrable_sq hj.aestronglyMeasurable).1 hj
  have hiM : Integrable (fun p : Ω × Vec d => scalarMean L T f p.1 p.2 ^ 2) (μ.prod volume) := by
    refine (integrable_prod_iff hm2.aestronglyMeasurable).2 ⟨ae_of_all _ hiSq, ?_⟩
    change Integrable (fun j => ∫ x, ‖scalarMean L T f j x ^ 2‖) μ
    simpa only [Real.norm_of_nonneg (sq_nonneg _), ← he] using hiE
  have haM := pairAverage_measurable L T hL f
  have hiA : Integrable (fun p : Vec d × Ω => pairAverage L T f p.1 p.2) (volume.prod μ) := by
    refine (integrable_prod_iff' haM.aestronglyMeasurable).2
      ⟨ae_of_all _ fun j => (pairAverage_integrable_bound L T f j).1, ?_⟩
    refine (integrable_const (‖f‖ ^ 2)).mono'
      (haM.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable) (ae_of_all _ fun j => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (pairAverage_integrable_bound L T f j).2
  refine ⟨hiE, hiC, ?_⟩
  calc
    _ = ∫ j, (∫ x, scalarMean L T f j x ^ 2) ∂μ := integral_congr_ae (ae_of_all _ he)
    _ = ∫ x, ∫ j, scalarMean L T f j x ^ 2 ∂μ := integral_integral_swap hiM
    _ = ∫ x, ∫ j, pairAverage L T f x j ∂μ := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      calc
        _ = ∫ j, pairAverage L T f x (τ x j) ∂μ :=
          integral_congr_ae ((hcov x).mono fun j hj => scalarMean_sq_eq_pairAverage L T f j _ x hj)
        _ = _ := by
          have h := integral_map (hτ x).measurable.aemeasurable
            ((haM.comp measurable_prodMk_left).aestronglyMeasurable :
              AEStronglyMeasurable (pairAverage L T f x) (μ.map (τ x)))
          rw [(hτ x).map_eq] at h
          exact h.symm
    _ = ∫ j, (∫ x, pairAverage L T f x j) ∂μ := integral_integral_swap hiA
    _ = _ := integral_congr_ae (ae_of_all _ (integral_pairAverage L T f))

private theorem autocorr_continuous_of_bound {E : Type*} [NormedAddCommGroup E]
    {F : E → ℝ} (h : ∀ f g, |F f - F g| ≤ ‖f - g‖ * (‖f‖ + ‖g‖)) :
    Continuous F := by
  refine continuous_iff_continuousAt.2 fun g => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous (fun f : E => ‖f - g‖ * (‖f‖ + ‖g‖)) := by fun_prop
  have ht := hc.continuousAt (x := g)
  simp only [ContinuousAt, sub_self, norm_zero, zero_mul] at ht
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun f => by simpa only [Real.norm_eq_abs] using h f g) ht

private theorem abs_energy_sub_le (S : StronglyContinuousContractionSemigroup (ScalarL2 d))
    (f g : ScalarL2 d) :
    |‖S T f‖ ^ 2 - ‖S T g‖ ^ 2| ≤ ‖f - g‖ * (‖f‖ + ‖g‖) := by
  have hsub : |‖S T f‖ - ‖S T g‖| ≤ ‖f - g‖ := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← map_sub]
    exact S.norm_apply_le T (f - g)
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  rw [mul_comm (‖S T f‖ + ‖S T g‖)]
  exact mul_le_mul hsub (add_le_add (S.norm_apply_le T f) (S.norm_apply_le T g))
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)

/-- Both annealed expressions depend continuously on the real L² datum, so an
identity on compactly supported continuous data extends by density (11:209–212). -/
theorem autocorr_continuous_datum [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hL : Measurable (Function.uncurry L))
    (S : Ω → StronglyContinuousContractionSemigroup
      (Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))))
    (hS : ∀ j, isWholeSpacePathSemigroup (L j) (S j)) :
    Continuous (fun f => ∫ j, ‖S j T f‖ ^ 2 ∂μ) ∧
      Continuous (fun f => ∫ j, autocorrConditionalPair L T f j ∂μ) := by
  constructor
  · apply autocorr_continuous_of_bound
    intro f g
    rw [← integral_sub (integrable_autocorr_energy L T μ hL hS f)
      (integrable_autocorr_energy L T μ hL hS g), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := ‖f - g‖ * (‖f‖ + ‖g‖))
      (ae_of_all μ fun j => ?_)).trans_eq (by simp)
    simpa only [Real.norm_eq_abs] using (abs_energy_sub_le T (S j) f g)
  · have hi (f : ScalarL2 d) : Integrable (autocorrConditionalPair L T f) μ := by
      obtain ⟨hm, hb⟩ := pairCorrelation_measurable_bound L T hL f
      exact (integrable_const (‖f‖ ^ 2)).mono' hm.aestronglyMeasurable (ae_of_all _ hb)
    apply autocorr_continuous_of_bound
    intro f g
    rw [← integral_sub (hi f) (hi g), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := ‖f - g‖ * (‖f‖ + ‖g‖))
      (ae_of_all μ fun j => ?_)).trans_eq (by simp)
    let law := (L j 0).toMeasure.prod (L j 0).toMeasure
    have ht : Measurable (fun w : Paths d × Paths d => w.1 T - w.2 T) :=
      ((ContinuousPath.continuous_eval T).measurable.comp measurable_fst).sub
        ((ContinuousPath.continuous_eval T).measurable.comp measurable_snd)
    have hC (u : ScalarL2 d) :
        Integrable (fun w : Paths d × Paths d => scalarAutocorrelation u (w.1 T - w.2 T)) law := by
      exact (integrable_const (‖u‖ ^ 2)).mono'
        ((measurable_scalarAutocorrelation u).comp ht).aestronglyMeasurable
        (ae_of_all _ fun w => by simpa only [Real.norm_eq_abs] using
          scalarAutocorrelation_abs_le u (w.1 T - w.2 T))
    change ‖(∫ w : Paths d × Paths d, scalarAutocorrelation f (w.1 T - w.2 T) ∂law) -
      (∫ w : Paths d × Paths d, scalarAutocorrelation g (w.1 T - w.2 T) ∂law)‖ ≤ _
    rw [← integral_sub (hC f) (hC g)]
    refine (norm_integral_le_of_norm_le_const (C := ‖f - g‖ * (‖f‖ + ‖g‖))
      (ae_of_all law fun w => ?_)).trans_eq (by simp)
    simpa only [Real.norm_eq_abs] using (scalarAutocorrelation_abs_sub_le f g (w.1 T - w.2 T))

end SpontaneousStochasticity.Autocorr
