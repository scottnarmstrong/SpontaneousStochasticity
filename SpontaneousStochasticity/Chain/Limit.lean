module

public import SpontaneousStochasticity.Statements.Defs.AnnealedPathLaw
public import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
public import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
import SpontaneousStochasticity.Viscous.Assembly.PathLawMeasurable
import SpontaneousStochasticity.Viscous.Tests.Uniqueness
import SpontaneousStochasticity.AnnealedMoments.Tail
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # Weak convergence of the sample-averaged path laws -/

public section

namespace SpontaneousStochasticity.Chain

open Homogenization MarkovProcess MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {d : ℕ} {gamma : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {A : Set (ShellSequence d)} {hAr : A ⊆ OmegaReg d gamma} {L : A → Vec d → PathLaw d}
  {viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d}

/-- A fixed sequence of positive viscosities approaching zero. -/
@[expose] noncomputable def chainViscosity (n : ℕ) : {v : ℝ // 0 < v} :=
  ⟨1 / ((n : ℝ) + 1), by positivity⟩

theorem tendsto_chainViscosity :
    Tendsto (fun n => (chainViscosity n).1) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- At every regular sample and start in the supplied limit family, the fixed
viscosity sequence converges weakly by its Lévy–Prokhorov characterization. -/
theorem chain_quenched_tendsto (hL : IsInviscidLimitFamily P viscous A hAr L)
    (j : A) (x : Vec d) :
    Tendsto (fun n => viscous ⟨j.1, hAr j.2⟩ (chainViscosity n) x) atTop (𝓝 (L j x)) := by
  let : MetricSpace (ContinuousPath (Vec d)) := TopologicalSpace.metrizableSpaceMetric _
  have h : Tendsto (fun n => LevyProkhorov.ofMeasure
      (viscous ⟨j.1, hAr j.2⟩ (chainViscosity n) x)) atTop
      (𝓝 (LevyProkhorov.ofMeasure (L j x))) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨δ, hδ, hloc⟩ := hL.2.2.2 j {x} isCompact_singleton ε hε
    exact (tendsto_chainViscosity.eventually_lt_const hδ).mono fun n hn =>
      hloc (chainViscosity n) hn x (Set.mem_singleton _)
  exact LevyProkhorov.continuous_toMeasure_probabilityMeasure.continuousAt.tendsto.comp h

/-- Uniqueness identifies the positive-viscosity sections with the canonical
jointly measurable sections, including after restriction to the supplied carrier. -/
theorem chain_measurable_viscous (hd : 2 ≤ d) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (hvis : ∀ j nu, IsViscousPathFamily hg j nu (viscous j nu))
    (hAr : A ⊆ OmegaReg d gamma) (nu : {v : ℝ // 0 < v}) :
    @Measurable _ _ inferInstance (borel (PathLaw d))
      (Function.uncurry (fun j : A => viscous ⟨j.1, hAr j.2⟩ nu)) := by
  let r : A → OmegaReg d gamma := fun j => ⟨j.1, hAr j.2⟩
  have hr : Measurable r := measurable_subtype_coe.subtype_mk
  have h (j : OmegaReg d gamma) : viscous j nu = Viscous.livePathLawFor hd hg j nu :=
    Viscous.isViscousPathFamily_unique hd (hvis j nu)
      (Viscous.livePathLawFor_isViscousPathFamily hd hg j nu)
  simp_rw [h]
  exact (Viscous.measurable_uncurry_viscousPathLaw hd hg nu).comp
    ((hr.comp measurable_fst).prodMk measurable_snd)

/-- The supplied limit is measurable jointly in the sample and start on all
of its carrier, using the same positive-viscosity sequence at every pair. -/
theorem chain_measurable_limit (hd : 2 ≤ d) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (hvis : ∀ j nu, IsViscousPathFamily hg j nu (viscous j nu))
    (hL : IsInviscidLimitFamily P viscous A hAr L) :
    @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L) := by
  let : MeasurableSpace (PathLaw d) := borel (PathLaw d)
  let : BorelSpace (PathLaw d) := ⟨rfl⟩
  let F (n : ℕ) (p : A × Vec d) :=
    viscous ⟨p.1.1, hAr p.1.2⟩ (chainViscosity n) p.2
  exact measurable_of_tendsto_metrizable (f := F)
    (fun n => chain_measurable_viscous hd hg hvis hAr (chainViscosity n))
    (tendsto_pi_nhds.2 fun p => chain_quenched_tendsto hL p.1 p.2)

/-- Bounded continuous tests pass through the sample average by dominated
convergence under the probability law on the full-measure sample subtype. -/
theorem chain_annealed_tendsto (P : ProbabilityMeasure (ShellSequence d))
    {A : Set (ShellSequence d)} (hA : MeasurableSet A) (hfull : P.toMeasure A = 1)
    (Lν : ℕ → A → Vec d → PathLaw d) (L : A → Vec d → PathLaw d)
    (hν : ∀ n, @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry (Lν n)))
    (hL : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L))
    (ht : ∀ᵐ j : A ∂(P.toMeasure.comap ((↑) : A → ShellSequence d)),
      Tendsto (fun n => Lν n j 0) atTop (𝓝 (L j 0))) :
    Tendsto (fun n => annealedPathLaw P hA hfull (Lν n) (hν n)) atTop
      (𝓝 (annealedPathLaw P hA hfull L hL)) := by
  let μ := P.toMeasure.comap ((↑) : A → ShellSequence d)
  have hprob : μ Set.univ = 1 := by
    rw [show μ = P.toMeasure.comap ((↑) : A → ShellSequence d) from rfl,
      (MeasurableEmbedding.subtype_coe hA).comap_apply, Set.image_univ, Subtype.range_coe, hfull]
  apply ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mpr
  intro f
  let : MeasurableSpace (PathLaw d) := borel (PathLaw d)
  let : BorelSpace (PathLaw d) := ⟨rfl⟩
  let I (Q : PathLaw d) : ℝ≥0∞ :=
    ∫⁻ w, (f w : ℝ≥0∞) ∂Q.toMeasure
  have hI : Continuous I := ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction f
  have hf : Measurable (fun w => (f w : ℝ≥0∞)) := measurable_coe_nnreal_ennreal.comp f.continuous.measurable
  simp_rw [AnnealedMoments.lintegral_annealedPathLaw P hA hfull _ hf]
  let B := dist f 0
  have hbound (w : ContinuousPath (Vec d)) : (f w : ℝ≥0∞) ≤ ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    have h := BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := 0) w
    change dist ((f w : ℝ≥0) : ℝ) (0 : ℝ) ≤ B at h
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)] at h
  refine tendsto_lintegral_of_dominated_convergence (fun _ : A => ENNReal.ofReal B) ?_ ?_ ?_ ?_
  · intro n
    exact hI.measurable.comp ((hν n).comp (measurable_id.prodMk measurable_const))
  · intro n
    refine Filter.Eventually.of_forall fun j => ?_
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal B) hbound).trans_eq ?_
    rw [lintegral_const, measure_univ, mul_one]
  · rw [lintegral_const, hprob, mul_one]
    exact ENNReal.ofReal_ne_top
  · exact ht.mono fun _ h => hI.continuousAt.tendsto.comp h

end SpontaneousStochasticity.Chain
