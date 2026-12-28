module

public import SpontaneousStochasticity.Statements.Defs.BoundedLipschitzDist
public import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
public import SpontaneousStochasticity.Statements.Defs.RescaledTimeLaw
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Continuity

/-! # The common event at vanishing viscosity -/

public section

namespace SpontaneousStochasticity.Gauss

open Filter Homogenization MarkovProcess MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-- The dyadic viscosities. -/
@[expose] noncomputable def gaussianDyadicViscosity (gamma : ℝ) (m : ℤ)
    (n : ℕ) : {v : ℝ // 0 < v} :=
  ⟨(2⁻¹ : ℝ) ^ n * Real.rpow 3 (gamma * (m : ℝ)),
    mul_pos (pow_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)⟩

theorem gaussianDyadicViscosity_le (gamma : ℝ) (m : ℤ) (n : ℕ) :
    (gaussianDyadicViscosity gamma m n).1 ≤ Real.rpow 3 (gamma * (m : ℝ)) := by
  exact mul_le_of_le_one_left (Real.rpow_nonneg (by norm_num) _)
    (pow_le_one₀ (by norm_num) (by norm_num))

private theorem gaussianDyadicViscosity_tendsto (gamma : ℝ) (m : ℤ) :
    Tendsto (fun n => (gaussianDyadicViscosity gamma m n).1) atTop (𝓝 0) := by
  simpa only [gaussianDyadicViscosity, zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ))
      (by norm_num) (by norm_num)).mul_const (Real.rpow 3 (gamma * (m : ℝ)))

/-- The weak convergence of the normalized time marginals holds on all of the
supplied limit family's carrier, including along the dyadic sequence. -/
theorem gaussian_rescaledTimeLaw_tendsto {d : ℕ} {gamma cstar : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (hcstar : 0 < cstar)
    (t : ℝ≥0) (ht : 0 < t) (m : ℤ)
    {P : ProbabilityMeasure (ShellSequence d)}
    {viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d}
    {A : Set (ShellSequence d)} {hAreg : A ⊆ OmegaReg d gamma}
    {L : A → Vec d → PathLaw d} (hL : IsInviscidLimitFamily P viscous A hAreg L)
    (j : A) (x : Vec d) :
    Tendsto (fun n => rescaledTimeLaw hg hcstar t ht
      (viscous ⟨j.1, hAreg j.2⟩ (gaussianDyadicViscosity gamma m n) x))
      atTop (𝓝 (rescaledTimeLaw hg hcstar t ht (L j x))) := by
  let : MetricSpace (ContinuousPath (Vec d)) := TopologicalSpace.metrizableSpaceMetric _
  have hDist : Tendsto (fun n => LevyProkhorov.ofMeasure
      (viscous ⟨j.1, hAreg j.2⟩ (gaussianDyadicViscosity gamma m n) x))
      atTop (𝓝 (LevyProkhorov.ofMeasure (L j x))) := by
    refine Metric.tendsto_nhds.2 fun eps heps => ?_
    obtain ⟨delta, hdelta, h⟩ := hL.2.2.2 j {x} isCompact_singleton eps heps
    filter_upwards [(gaussianDyadicViscosity_tendsto gamma m).eventually_lt_const hdelta] with n hn
    exact h _ hn x (mem_singleton x)
  have hWeak : Tendsto (fun n => viscous ⟨j.1, hAreg j.2⟩
      (gaussianDyadicViscosity gamma m n) x) atTop (𝓝 (L j x)) :=
    LevyProkhorov.continuous_toMeasure_probabilityMeasure.continuousAt.tendsto.comp hDist
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hWeak
    ((ContinuousPath.continuous_eval t).const_smul (inviscidSpreadingLength hg hcstar t)⁻¹)

/-- Intersecting the event of infinitely many good indices with a full-measure
carrier preserves the uniform lower bound for the individual events. -/
theorem gaussian_measure_frequently {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (A : Set Ω) (hAm : MeasurableSet A) (hA : P.toMeasure A = 1)
    (E : ℕ → Set Ω) (hEm : ∀ n, MeasurableSet (E n))
    (p : ℝ≥0∞) (hp : ∀ n, p ≤ P.toMeasure (E n)) :
    MeasurableSet (A ∩ {j | ∃ᶠ n in atTop, j ∈ E n}) ∧
      p ≤ P.toMeasure (A ∩ {j | ∃ᶠ n in atTop, j ∈ E n}) := by
  let U (n : ℕ) := ⋃ i ≥ n, E i
  have hU (n : ℕ) : MeasurableSet (U n) :=
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => hEm _
  have hanti : Antitone U := fun _ _ hab => iUnion₂_mono' fun i hi => ⟨i, hab.trans hi, subset_rfl⟩
  have hEq : {j | ∃ᶠ n in atTop, j ∈ E n} = ⋂ n, U n := by
    ext j
    simp only [mem_ofPred_eq, frequently_atTop, mem_iInter, U, mem_iUnion, exists_prop]
  rw [hEq]
  refine ⟨hAm.inter (MeasurableSet.iInter hU), ?_⟩
  have hAae : ∀ᵐ j ∂P.toMeasure, j ∈ A :=
    (mem_ae_iff_prob_eq_one hAm).2 hA
  rw [Measure.measure_inter_eq_of_ae hAae,
    hanti.measure_iInter (fun n => (hU n).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
  exact le_iInf fun n => (hp n).trans (measure_mono (subset_iUnion₂ (s := fun i (_ : i ≥ n) => E i) n le_rfl))

/-- A fixed bound in bounded-Lipschitz distance passes to a weak limit whenever
it holds at arbitrarily late indices of the convergent sequence. -/
theorem gaussian_boundedLipschitzDist_le_of_frequently {d : ℕ}
    {mu : ℕ → ProbabilityMeasure (Vec d)} {limit eta : ProbabilityMeasure (Vec d)}
    {b : ℝ} (hlim : Tendsto mu atTop (𝓝 limit))
    (hb : ∃ᶠ n in atTop, boundedLipschitzDist (mu n) eta ≤ b) :
    boundedLipschitzDist limit eta ≤ b := by
  have hf (g : Vec d →ᵇ ℝ) := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim) g
  apply csSup_le
  · exact ⟨0, 0, 0, le_rfl, by simp, by simp, by simp⟩
  · rintro _ ⟨g, K, hK, hnorm, hLip, rfl⟩
    refine le_of_tendsto_of_frequently ((hf g).sub_const _).abs (hb.mono fun n hn => ?_)
    apply le_trans _ hn
    apply le_csSup
    · refine ⟨2, ?_⟩
      rintro _ ⟨f, L, hL, hFL, _, rfl⟩
      have hF : ‖f‖ ≤ 1 := le_trans (le_add_of_nonneg_right hL) hFL
      calc
        _ ≤ |∫ x, f x ∂(mu n).toMeasure| + |∫ x, f x ∂eta.toMeasure| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add
          ((by simpa only [Real.norm_eq_abs] using
            (BoundedContinuousFunction.norm_integral_le_norm (μ := (mu n).toMeasure) f) :
              |∫ x, f x ∂(mu n).toMeasure| ≤ ‖f‖).trans hF)
          ((by simpa only [Real.norm_eq_abs] using
            (BoundedContinuousFunction.norm_integral_le_norm (μ := eta.toMeasure) f) :
              |∫ x, f x ∂eta.toMeasure| ≤ ‖f‖).trans hF)
        _ = 2 := by norm_num
    · exact ⟨g, K, hK, hnorm, hLip, rfl⟩

end SpontaneousStochasticity.Gauss
