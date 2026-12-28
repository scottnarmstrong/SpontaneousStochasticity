module

public import SpontaneousStochasticity.TranslationSpectral.BoundedCalculus
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.MeasureTheory.Measure.Continuity

/-! # The joint spectral resolution

The projections are the indicator multipliers. Their normalized,
multiplicative and strongly countably additive action follows from the
bounded calculus and from convergence of indicator functions in scalar L².
-/

public section

namespace SpontaneousStochasticity.TranslationSpectral

open MeasureTheory BoundedContinuousFunction Set Filter
open scoped ENNReal ComplexInnerProductSpace Topology symmDiff

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (U : E → H ≃ₗᵢ[ℂ] H)
  (hzero : ∀ v, U 0 v = v) (hadd : ∀ x y v, U (x + y) v = U x (U y v))
  (hcont : ∀ f, Continuous fun x => U x f)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] in
private theorem norm_indicator_one_le (s : Set E) (ξ : E) :
    ‖s.indicator (fun _ => (1 : ℂ)) ξ‖ ≤ 1 := by
  by_cases h : ξ ∈ s <;> simp [h]

/-- The projection assigned to a Borel set of frequencies. -/
noncomputable def unitarySpectralProjection (s : Set E) (hs : MeasurableSet s) : H →L[ℂ] H :=
  unitaryBoundedMultiplier U hzero hadd hcont (s.indicator fun _ => (1 : ℂ))
    (measurable_const.indicator hs) (norm_indicator_one_le s)

/-- In cyclic coordinates, a spectral projection is the indicator of its Borel set. -/
theorem unitarySpectralProjection_apply (s : Set E) (hs : MeasurableSet s) (f : H) :
    unitarySpectralProjection U hzero hadd hcont s hs f =
      unitaryCyclicIsometry U hzero hadd f (hcont f)
        (indicatorConstLp 2 hs (measure_ne_top
          (unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure E) _) 1) := by
  unfold unitarySpectralProjection
  rw [unitaryBoundedMultiplier_apply U hzero hadd hcont _ _ _ f
    (memLp_indicator_const 2 hs 1 (Or.inr (measure_ne_top _ _)))]
  unfold unitarySpectralApply indicatorConstLp
  rfl

/-- The projection measure is normalized. -/
theorem unitarySpectralProjection_univ :
    unitarySpectralProjection U hzero hadd hcont univ MeasurableSet.univ =
      ContinuousLinearMap.id ℂ H := by
  ext f
  let μ : Measure E := unitaryCoefficientMeasure U hzero hadd f (hcont f)
  have he : indicatorConstLp (μ := μ) 2 MeasurableSet.univ (measure_ne_top μ _) 1 =
      shellCharacterLp μ (0 : E) := by
    apply Lp.ext
    filter_upwards [indicatorConstLp_coeFn (μ := μ) (p := 2)
      (hs := MeasurableSet.univ) (hμs := measure_ne_top μ _) (c := (1 : ℂ)),
      ae_shellCharacterLp μ (0 : E)] with ξ h₁ h₂
    rw [h₁, h₂]
    simp
  rw [unitarySpectralProjection_apply, he, unitaryCyclicIsometry_character, hzero]
  rfl

/-- Intersection corresponds to composition of the spectral projections. -/
theorem unitarySpectralProjection_inter {s t : Set E} (hs : MeasurableSet s)
    (ht : MeasurableSet t) :
    unitarySpectralProjection U hzero hadd hcont (s ∩ t) (hs.inter ht) =
      (unitarySpectralProjection U hzero hadd hcont s hs).comp
        (unitarySpectralProjection U hzero hadd hcont t ht) := by
  unfold unitarySpectralProjection
  rw [← unitaryBoundedMultiplier_mul]
  have he : (fun ξ => s.indicator (fun _ => (1 : ℂ)) ξ * t.indicator (fun _ => (1 : ℂ)) ξ) =
      (s ∩ t).indicator (fun _ => (1 : ℂ)) := by
    funext ξ
    by_cases h₁ : ξ ∈ s <;> by_cases h₂ : ξ ∈ t <;> simp [h₁, h₂]
  ext f
  let μ : Measure E := unitaryCoefficientMeasure U hzero hadd f (hcont f)
  have hl : MemLp ((s ∩ t).indicator fun _ => (1 : ℂ)) 2 μ :=
    memLp_indicator_const 2 (hs.inter ht) 1 (Or.inr (measure_ne_top μ _))
  have hr : MemLp (fun ξ => s.indicator (fun _ => (1 : ℂ)) ξ *
      t.indicator (fun _ => (1 : ℂ)) ξ) 2 μ := he.symm ▸ hl
  rw [unitaryBoundedMultiplier_apply U hzero hadd hcont _ _ _ f hl,
    unitaryBoundedMultiplier_apply U hzero hadd hcont _ _ _ f hr]
  unfold unitarySpectralApply
  congr 1
  exact MemLp.toLp_congr _ _ (.of_forall (congrFun he.symm))

/-- A Borel-set multiplier is self-adjoint in the inner product. -/
theorem unitarySpectralProjection_isSymmetric (s : Set E) (hs : MeasurableSet s) :
    (unitarySpectralProjection U hzero hadd hcont s hs : H →ₗ[ℂ] H).IsSymmetric := by
  apply (LinearMap.isSymmetric_iff_inner_map_self_real _).mpr
  intro f
  let μ : Measure E := unitaryCoefficientMeasure U hzero hadd f (hcont f)
  have hm : MemLp (s.indicator (fun _ => (1 : ℂ))) 2 μ :=
    memLp_indicator_const 2 hs 1 (Or.inr (measure_ne_top _ _))
  have he : (s.indicator fun _ => (1 : ℂ)) = fun ξ => ((s.indicator fun _ => (1 : ℝ)) ξ : ℂ) := by
    funext ξ
    by_cases hξ : ξ ∈ s <;> simp [hξ]
  rw [← inner_conj_symm, Complex.conj_conj]
  change ⟪f, unitarySpectralProjection U hzero hadd hcont s hs f⟫ =
    (starRingEnd ℂ) ⟪f, unitarySpectralProjection U hzero hadd hcont s hs f⟫
  unfold unitarySpectralProjection
  rw [unitaryBoundedMultiplier_apply U hzero hadd hcont _ _ _ f hm, inner_unitarySpectralApply,
    he, integral_complex_ofReal, Complex.conj_ofReal]

/-- The diagonal matrix element of the resolution recovers the scalar coefficient measure. -/
theorem inner_unitarySpectralProjection (s : Set E) (hs : MeasurableSet s) (f : H) :
    ⟪f, unitarySpectralProjection U hzero hadd hcont s hs f⟫ =
      (unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure E).real s := by
  unfold unitarySpectralProjection
  rw [unitaryBoundedMultiplier_apply U hzero hadd hcont _ _ _ f
    (memLp_indicator_const 2 hs 1 (Or.inr (measure_ne_top _ _))), inner_unitarySpectralApply,
    integral_indicator hs, setIntegral_const, Complex.real_smul, mul_one]

/-- The original representation is the multiplier by the positive Fourier character. -/
theorem unitaryBoundedMultiplier_character (x : E) (f : H) :
    unitaryBoundedMultiplier U hzero hadd hcont (innerProbChar x) (innerProbChar x).continuous.measurable (M := 1)
      (fun ξ => by rw [innerProbChar_apply, Complex.norm_exp_ofReal_mul_I]) f = U x f := by
  let μ : Measure E := unitaryCoefficientMeasure U hzero hadd f (hcont f)
  have hm : MemLp (innerProbChar x) 2 μ :=
    MemLp.of_bound (innerProbChar x).continuous.aestronglyMeasurable 1
      (ae_of_all _ fun ξ => by rw [innerProbChar_apply, Complex.norm_exp_ofReal_mul_I])
  rw [unitaryBoundedMultiplier_apply U hzero hadd hcont _ _ _ f hm]
  unfold unitarySpectralApply
  have he : hm.toLp (innerProbChar x) = shellCharacterLp μ x :=
    Lp.ext (hm.coeFn_toLp.trans (ae_shellCharacterLp μ x).symm)
  rw [he, unitaryCyclicIsometry_character]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem indicatorLp_accumulate_eq {μ : Measure E} [IsFiniteMeasure μ]
    (s : ℕ → Set E) (hs : ∀ i, MeasurableSet (s i)) (hd : Pairwise (Function.onFun Disjoint s))
    (n : ℕ) (hn : MeasurableSet (accumulate s n)) :
    indicatorConstLp (μ := μ) 2 hn (measure_ne_top μ _) (1 : ℂ) =
      ∑ i ∈ Finset.range (n + 1), indicatorConstLp 2 (hs i) (measure_ne_top μ _) (1 : ℂ) := by
  induction n with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton]
    apply Lp.ext
    filter_upwards [indicatorConstLp_coeFn (hs := hn) (hμs := measure_ne_top μ _) (c := (1 : ℂ)),
      indicatorConstLp_coeFn (hs := hs 0) (hμs := measure_ne_top μ _) (c := (1 : ℂ))]
      with ξ h₁ h₂
    rw [h₁, h₂, accumulate_zero_nat]
  | succ n ih =>
    have hm : MeasurableSet (accumulate s n) :=
      MeasurableSet.biUnion (Set.to_countable _) fun i _ => hs i
    rw [Finset.sum_range_succ, ← ih hm, ← indicatorConstLp_disjoint_union hm (hs (n + 1))
      (measure_ne_top μ _) (measure_ne_top μ _) (disjoint_accumulate hd (Nat.lt_succ_self n))]
    apply Lp.ext
    filter_upwards [indicatorConstLp_coeFn (hs := hn) (hμs := measure_ne_top μ _) (c := (1 : ℂ)),
      indicatorConstLp_coeFn (hs := hm.union (hs (n + 1))) (hμs := measure_ne_top μ _)
        (c := (1 : ℂ))] with ξ h₁ h₂
    rw [h₁, h₂, accumulate_succ]

/-- Countable additivity of the projection measure in the strong operator topology. -/
theorem tendsto_unitarySpectralProjection_sum (s : ℕ → Set E)
    (hs : ∀ i, MeasurableSet (s i)) (hd : Pairwise (Function.onFun Disjoint s)) (f : H) :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1),
      unitarySpectralProjection U hzero hadd hcont (s i) (hs i) f) atTop
      (𝓝 (unitarySpectralProjection U hzero hadd hcont (⋃ i, s i) (MeasurableSet.iUnion hs) f)) := by
  let μ : Measure E := unitaryCoefficientMeasure U hzero hadd f (hcont f)
  let J := unitaryCyclicIsometry U hzero hadd f (hcont f)
  have hm (n : ℕ) : MeasurableSet (accumulate s n) :=
    MeasurableSet.biUnion (Set.to_countable _) fun i _ => hs i
  have he (n : ℕ) : μ (accumulate s n ∆ ⋃ j, s j) = μ (⋃ j, s j) - μ (accumulate s n) := by
    have hu : accumulate s n ⊆ ⋃ j, s j := iUnion₂_subset fun j _ => subset_iUnion s j
    rw [symmDiff_of_le (show accumulate s n ≤ ⋃ j, s j from hu),
      measure_sdiff hu (hm n).nullMeasurableSet (measure_ne_top μ _)]
  have hlim : Tendsto (fun n => μ (accumulate s n ∆ ⋃ j, s j)) atTop (𝓝 0) := by
    simp_rw [he]
    simpa only [tsub_self, Function.comp_def] using
      (ENNReal.continuous_sub_left (measure_ne_top μ (⋃ j, s j))).continuousAt.tendsto.comp
        (tendsto_measure_iUnion_accumulate (μ := μ) (s := s))
  have hlp : Tendsto (fun n => indicatorConstLp (μ := μ) 2 (hm n) (measure_ne_top μ _) (1 : ℂ))
      atTop (𝓝 (indicatorConstLp 2 (MeasurableSet.iUnion hs) (measure_ne_top μ _) (1 : ℂ))) :=
    tendsto_indicatorConstLp_set (by norm_num) hlim
  have h := (J.continuous.tendsto _).comp hlp
  simpa only [Function.comp_def, indicatorLp_accumulate_eq s hs hd, J, map_sum,
    unitarySpectralProjection_apply] using h

end SpontaneousStochasticity.TranslationSpectral
