module

public import SpontaneousStochasticity.Coverage.Dilation.Datum
import SpontaneousStochasticity.DissipationTheorem.OrbitEnergy
public import SpontaneousStochasticity.Shell.Actions
import SpontaneousStochasticity.TailsTheorem.Carrier
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Annealed transport of the energy and its short-time limit -/

public section

namespace SpontaneousStochasticity.Coverage

open Filter Homogenization MarkovProcess MarkovProcess.Semigroup MeasureTheory Set
open Interfaces.Coverage Interfaces.Invariance
open scoped NNReal Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
variable {A B : Set (ShellSequence d)}

/-- The probability law pulled back to a measurable full subtype has mass one. -/
theorem dilation_sample_probability (hA : MeasurableSet A) (hfull : P.toMeasure A = 1) :
    IsProbabilityMeasure (P.toMeasure.comap (Subtype.val : A → ShellSequence d)) := by
  let μ := P.toMeasure.comap (Subtype.val : A → ShellSequence d)
  let : IsProbabilityMeasure (μ.map Subtype.val) := by
    change IsProbabilityMeasure ((P.toMeasure.comap (Subtype.val : A → ShellSequence d)).map Subtype.val)
    rw [TailsTheorem.tails_full_subtype_map P hA hfull]
    infer_instance
  exact Measure.isProbabilityMeasure_of_map (f := Subtype.val) measurable_subtype_coe.aemeasurable

private theorem dilation_preserving_between
    (hA : MeasurableSet A) (hAfull : P.toMeasure A = 1)
    (hB : MeasurableSet B) (hBfull : P.toMeasure B = 1)
    {φ : ShellSequence d → ShellSequence d} (hφ : MeasurePreserving φ P.toMeasure P.toMeasure)
    (F : B → A) (hF : ∀ j, (F j).1 = φ j.1) :
    MeasurePreserving F (P.toMeasure.comap Subtype.val) (P.toMeasure.comap Subtype.val) := by
  have he : (Subtype.val : A → ShellSequence d) ∘ F = φ ∘ (Subtype.val : B → ShellSequence d) :=
    funext hF
  have hEmb := MeasurableEmbedding.subtype_coe hA
  have hm : Measurable F := hEmb.measurable_comp_iff.mp
    (he.symm ▸ hφ.measurable.comp measurable_subtype_coe)
  refine ⟨hm, hEmb.map_injective ?_⟩
  rw [Measure.map_map measurable_subtype_coe hm, he,
    ← Measure.map_map hφ.measurable measurable_subtype_coe,
    TailsTheorem.tails_full_subtype_map P hB hBfull, hφ.map_eq,
    TailsTheorem.tails_full_subtype_map P hA hAfull]

/-- Pull both integrals back to a full sample event on which the dilated law
can also be evaluated. Path covariance then identifies the two energies. -/
theorem dilation_annealed_energy
    (hP : ShellLaw d gamma cstar P)
    (hA : MeasurableSet A) (hAfull : P.toMeasure A = 1)
    (hB : MeasurableSet B) (hBfull : P.toMeasure B = 1)
    (i D : B → A) (hi : ∀ j, (i j).1 = j.1)
    {L : A → Vec d → PathLaw d}
    (hL : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L))
    (S : A → StronglyContinuousContractionSemigroup
      (Lp ℝ 2 (volume.restrict (univ : Set (Vec d)))))
    (hS : ∀ j, isWholeSpacePathSemigroup (L j) (S j))
    {f F : Lp ℝ 2 (volume.restrict (univ : Set (Vec d)))} {m : ℕ} (hF : (⇑F) =ᵐ[volume] dilatedScalarDatum (⇑f) m)
    (clock t : ℝ≥0)
    (hD : ∀ j, (D j).1 = Shell.dilate gamma (m : ℤ) j.1)
    (hcov : ∀ j x, Scale.affinePullbackLaw 0 ((3 : ℝ) ^ (m : ℤ)) clock (L (i j) x) =
      L (D j) ((3 : ℝ) ^ (-(m : ℤ)) • x)) :
    let μ := P.toMeasure.comap (Subtype.val : A → ShellSequence d)
    (∫ j, ‖S j (clock * t) F‖ ^ 2 ∂μ) = ∫ j, ‖S j t f‖ ^ 2 ∂μ := by
  intro μ
  have hpi := dilation_preserving_between hA hAfull hB hBfull
    (MeasurePreserving.id P.toMeasure) i hi
  have hpD := dilation_preserving_between hA hAfull hB hBfull
    (Shell.measurePreserving_dilate hP (m : ℤ)) D hD
  have hmF := DissipationTheorem.dissipation_retained_measurable L hL S hS F (clock * t)
  have hmf := DissipationTheorem.dissipation_retained_measurable L hL S hS f t
  let ν := P.toMeasure.comap (Subtype.val : B → ShellSequence d)
  have pull {Q : B → A} (hQ : MeasurePreserving Q ν μ)
      {g : A → ℝ} (hg : Measurable g) :
      (∫ j, g j ∂μ) = ∫ j, g (Q j) ∂ν :=
    hQ.map_eq ▸ integral_map hQ.measurable.aemeasurable hg.aestronglyMeasurable
  calc
    (∫ j, ‖S j (clock * t) F‖ ^ 2 ∂μ) = ∫ j, ‖S (i j) (clock * t) F‖ ^ 2 ∂ν :=
      pull hpi hmF
    _ = ∫ j, ‖S (D j) t f‖ ^ 2 ∂ν := by
      apply integral_congr_ae
      exact ae_of_all _ fun j => congrArg (· ^ (2 : ℕ))
        (dilation_norm_eq (dilation_orbit_ae (hS (i j)) (hS (D j)) hF clock t (hcov j)))
    _ = ∫ j, ‖S j t f‖ ^ 2 ∂μ := (pull hpD hmf).symm

variable {L : A → Vec d → PathLaw d}
variable (S : A → StronglyContinuousContractionSemigroup
      (Lp ℝ 2 (volume.restrict (univ : Set (Vec d)))))

private theorem dilation_norm_energy_le (j : A) (t : ℝ≥0) (f : Lp ℝ 2 (volume.restrict (univ : Set (Vec d)))) :
    ‖S j t f‖ ^ 2 ≤ ‖f‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) ((S j).norm_apply_le t f) _

/-- Measurable retained energy is bounded by the initial energy. -/
theorem dilation_energy_integrable {μ : Measure A} [IsFiniteMeasure μ]
    (hL : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L))
    (hS : ∀ j, isWholeSpacePathSemigroup (L j) (S j)) (t : ℝ≥0) (f : Lp ℝ 2 (volume.restrict (univ : Set (Vec d)))) :
    Integrable (fun j => ‖S j t f‖ ^ 2) μ := by
  apply (integrable_const (‖f‖ ^ 2)).mono
    (DissipationTheorem.dissipation_retained_measurable L hL S hS f t).aestronglyMeasurable
  exact ae_of_all _ fun j => by
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using dilation_norm_energy_le S j t f

/-- The inverse dilated clock tends to zero as the spatial scale increases. -/
private theorem dilation_short_clock {gamma : ℝ} (hg : gamma < 2) (t : ℝ≥0) :
    Tendsto (fun m : ℕ => (Real.toNNReal ((3 : ℝ) ^ ((2 - gamma) * (m : ℝ))))⁻¹ * t)
      atTop (𝓝 0) := by
  let a : ℝ := (3 : ℝ) ^ (2 - gamma)
  have ha : 1 < a := Real.one_lt_rpow (by norm_num) (sub_pos.mpr hg)
  let r : ℝ≥0 := a.toNNReal
  have hr : 1 < r := by
    exact_mod_cast (show (1 : ℝ) < (r : ℝ) by
      rwa [Real.coe_toNNReal _ (zero_le_one.trans ha.le)])
  have hstep (m : ℕ) :
      Real.toNNReal ((3 : ℝ) ^ ((2 - gamma) * (m : ℝ))) = r ^ m := by
    rw [Real.rpow_mul_natCast (by norm_num), Real.toNNReal_pow (zero_le_one.trans ha.le)]
  simpa only [hstep, inv_pow, zero_mul] using
    (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (inv_lt_one_of_one_lt₀ hr)).mul_const t

/-- Rescale the annealed identity to the inverse clock and apply dominated convergence
to the original datum at time zero. -/
theorem dilation_mean_loss {μ : Measure A} [IsFiniteMeasure μ]
    (hL : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L))
    (hS : ∀ j, isWholeSpacePathSemigroup (L j) (S j))
    (hg : gamma < 2) (f : Lp ℝ 2 (volume.restrict (univ : Set (Vec d))))
    (F : ℕ → Lp ℝ 2 (volume.restrict (univ : Set (Vec d)))) (hF : ∀ m, ‖F m‖ = ‖f‖)
    (henergy : ∀ (t : ℝ≥0), 0 < t → ∀ m : ℕ,
      let clock := Real.toNNReal ((3 : ℝ) ^ ((2 - gamma) * (m : ℝ)))
      (∫ j, ‖S j (clock * t) (F m)‖ ^ 2 ∂μ) = ∫ j, ‖S j t f‖ ^ 2 ∂μ)
    {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (fun m => ∫ j, ‖F m‖ ^ 2 - ‖S j t (F m)‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  let clock (m : ℕ) := Real.toNNReal ((3 : ℝ) ^ ((2 - gamma) * (m : ℝ)))
  let s (m : ℕ) := (clock m)⁻¹ * t
  have hclock (m : ℕ) : 0 < clock m :=
    Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)
  have hs (m : ℕ) : 0 < s m := mul_pos (inv_pos.mpr (hclock m)) ht
  have heq (m : ℕ) :
      (∫ j, ‖S j t (F m)‖ ^ 2 ∂μ) = ∫ j, ‖S j (s m) f‖ ^ 2 ∂μ := by
    have hm := henergy (s m) (hs m) m
    change (∫ j, ‖S j (clock m * s m) (F m)‖ ^ 2 ∂μ) = _ at hm
    simpa only [s, ← mul_assoc, mul_inv_cancel₀ (hclock m).ne', one_mul] using hm
  have hlim : Tendsto (fun m => ∫ j, ‖f‖ ^ 2 - ‖S j (s m) f‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero A ℝ (μ := μ)]
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖ ^ 2) (fun m => ?_)
      (integrable_const _) (fun m => ae_of_all _ fun j => ?_) (ae_of_all _ fun j => ?_)
    · exact aestronglyMeasurable_const.sub
        (dilation_energy_integrable S (μ := μ) hL hS (s m) f).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sub_nonneg.mpr (dilation_norm_energy_le S j (s m) f))]
      exact sub_le_self _ (sq_nonneg _)
    · have h : Tendsto (fun n => S j (s n) f) atTop (𝓝 f) := by
        have h' := (S j).tendsto 0 f |>.comp (dilation_short_clock hg t)
        rw [(S j).zero_apply] at h'
        exact h'
      have h' : Tendsto (fun n => ‖f‖ ^ 2 - ‖S j (s n) f‖ ^ 2) atTop
          (𝓝 (‖f‖ ^ 2 - ‖f‖ ^ 2)) := (h.norm.pow 2).const_sub (‖f‖ ^ 2)
      rwa [sub_self] at h'
  apply hlim.congr
  intro m
  rw [integral_sub (integrable_const _) (dilation_energy_integrable S (μ := μ) hL hS (s m) f),
    integral_sub (integrable_const _) (dilation_energy_integrable S (μ := μ) hL hS t (F m)),
    hF m, heq m]

end SpontaneousStochasticity.Coverage
