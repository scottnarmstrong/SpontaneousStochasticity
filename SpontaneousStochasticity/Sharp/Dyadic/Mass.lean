module

public import SpontaneousStochasticity.Sharp.Interfaces
import SpontaneousStochasticity.Sharp.Dyadic.Grid
import SpontaneousStochasticity.Gauss.Observations
import MarkovProcess.Path.Exhaustion

/-! Removing killing and spatial cutoffs by a strict survival estimate. -/

public section

namespace SpontaneousStochasticity.Sharp.Dyadic

open Gauss Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set Viscous
open scoped ENNReal NNReal BoundedContinuousFunction

noncomputable section

variable {d : ℕ} {l h : ℝ} {x z : Vec d} {L : Vec d → PathLaw d}

/-- Unrestricted transition expectation at a physical time. -/
@[expose] def transition (L : Vec d → PathLaw d) (h : ℝ) (f : Vec d → ℝ) (x : Vec d) : ℝ :=
  ∫ w, f (w h.toNNReal) ∂(L x).toMeasure

/-- The path has stayed inside the open set through the observation time. -/
@[expose] def survival (Q : Set (Vec d)) (h : ℝ) : Set (ContinuousPath (Vec d)) :=
  {w | ENNReal.ofReal h < ContinuousPath.exitTime Q w}

theorem measurable_survival {Q : Set (Vec d)} (hQ : IsOpen Q) (h : ℝ) :
    MeasurableSet (survival Q h) :=
  measurableSet_lt measurable_const (ContinuousPath.measurable_exitTime Q hQ)

theorem stays {Q : Set (Vec d)} {w : ContinuousPath (Vec d)} (hw : w ∈ survival Q h)
    {s : ℝ} (hs : s ≤ h) : w s.toNNReal ∈ Q :=
  ContinuousPath.mem_of_lt_exitTime Q w _ ((ENNReal.ofReal_le_ofReal hs).trans_lt hw)

theorem obs_integrable (μ : PathLaw d) (h : ℝ) {f : Vec d → ℝ} (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) : Integrable (fun w => f (w h.toNNReal)) μ.toMeasure :=
  Integrable.of_bound (hf.comp (ContinuousPath.continuous_eval h.toNNReal).measurable).aestronglyMeasurable
    1 (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hb _)

theorem mean_bound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hb : ∀ x, |f x| ≤ 1) : |∫ x, f x ∂μ| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  simpa only [probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := 1)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x))

theorem heat_bound {f : Vec d → ℝ} (hf : ∀ x, |f x| ≤ 1) (s : ℝ) (x : Vec d) :
    |heat s f x| ≤ 1 :=
  mean_bound _ (fun y => hf (x + y))

theorem transition_bound {f : Vec d → ℝ} (hf : ∀ x, |f x| ≤ 1) (L : Vec d → PathLaw d)
    (s : ℝ) (x : Vec d) : |transition L s f x| ≤ 1 :=
  mean_bound (L x).toMeasure (fun w => hf (w s.toNNReal))

/-- The killed average of a test bounded by one controls the lost mass. -/
theorem lost_mass (hl : 0 < l) {f : Vec d → ℝ} (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) :
    (L x).toMeasure.real (survival (openCube z l) h)ᶜ ≤
      |killed (openCube z l) L h f x - 1| := by
  rw [probReal_compl_eq_one_sub (measurable_survival (cube_open z hl) h)]
  have he : killed (openCube z l) L h f x ≤
      (L x).toMeasure.real (survival (openCube z l) h) := by
    refine (integral_mono (obs_integrable (L x) h hf hb).integrableOn
      (integrable_const (1 : ℝ)) (fun w => (le_abs_self _).trans (hb _))).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, mul_one]
    rfl
  linarith [neg_le_abs (killed (openCube z l) L h f x - 1)]

/-- On survival in the smaller cube the cutoff and killing in the larger cube
leave the terminal observable unchanged. -/
theorem remove_killing (hl : 0 < l) {f g : Vec d → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf' : ∀ x, |f x| ≤ 1) (hg' : ∀ x, |g x| ≤ 1)
    (he : EqOn g f (openCube z l)) :
    |transition L h f x - killed (openCube z (3*l)) L h g x| ≤
      2 * (L x).toMeasure.real (survival (openCube z l) h)ᶜ := by
  let Q := openCube z (3*l)
  let A := survival Q h
  have hm := measurable_survival (cube_open z (by positivity : 0 < 3*l)) h
  have hs := measurable_survival (cube_open z hl) h
  have hh := (obs_integrable (L x) h hg hg').indicator hm
  change |transition L h f x - ∫ w in A, g (w h.toNNReal) ∂(L x).toMeasure| ≤ _
  change MeasurableSet A at hm
  unfold transition
  rw [← integral_indicator hm, ← zero_add (2 * (L x).toMeasure.real (survival (openCube z l) h)ᶜ)]
  apply gaussian_integral_sub_le_exception _ (obs_integrable (L x) h hf hf') hh
    hs.compl le_rfl (by norm_num)
  · intro w hw
    have hw' := notMem_compl_iff.mp hw
    have ha : w ∈ A := lt_of_lt_of_le hw'
      (ContinuousPath.exitTime_mono (cube_mono z (by linarith : l ≤ 3*l)) w)
    rw [indicator_of_mem ha, he (stays hw' le_rfl), sub_self, abs_zero]
  · intro w _
    refine (abs_sub _ _).trans ?_
    by_cases hw : w ∈ A
    · rw [indicator_of_mem hw]
      linarith [hf' (w h.toNNReal), hg' (w h.toNNReal)]
    · rw [indicator_of_notMem hw, abs_zero]
      linarith [hf' (w h.toNNReal)]

end

end SpontaneousStochasticity.Sharp.Dyadic
