module

public import SpontaneousStochasticity.Sharp.Dyadic.Mass
import SpontaneousStochasticity.Gauss.Observations
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Deterministic restart and averaging errors along a path. -/

public section

namespace SpontaneousStochasticity.Sharp.Dyadic

open Gauss Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set Viscous
open scoped ENNReal NNReal BoundedContinuousFunction

noncomputable section

variable {d : ℕ} {L : Vec d → PathLaw d} {P : SubMarkovKernelSemigroup (Vec d)}
  {f g : Vec d → ℝ} {a s t : ℝ}

private theorem kernel_eq (h : IsStrongMarkovPathFamily L P) (hf : Measurable f)
    (t : ℝ) (x : Vec d) : transition L t f x = ∫ y, f y ∂P t.toNNReal x := by
  rw [← h.2.2.2.1]
  exact (integral_map (ContinuousPath.continuous_eval _).measurable.aemeasurable
    hf.aestronglyMeasurable).symm

theorem transition_measurable (h : IsStrongMarkovPathFamily L P) (hf : Measurable f)
    (t : ℝ) : Measurable (transition L t f) := by
  rw [funext (kernel_eq h hf t)]
  exact hf.stronglyMeasurable.integral_kernel.measurable

theorem transition_zero (h : IsStrongMarkovPathFamily L P) (hf : Measurable f)
    (x : Vec d) : transition L 0 f x = f x := by
  rw [kernel_eq h hf, Real.toNNReal_zero, P.zero, Kernel.id_apply, integral_dirac]

/-- At deterministic times the transition kernels of the path law compose. -/
theorem restart (h : IsStrongMarkovPathFamily L P) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) (hs : 0 ≤ s) (ht : 0 ≤ t) (x : Vec d) :
    transition L (s+t) f x = transition L s (transition L t f) x := by
  have hi : Integrable f (P (s.toNNReal + t.toNNReal) x) := by
    rw [← h.2.2.2.1]
    exact Integrable.of_bound hf.aestronglyMeasurable 1
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hb y)
  rw [P.add] at hi
  rw [kernel_eq h hf, Real.toNNReal_add hs ht, P.add,
    kernel_eq h (transition_measurable h hf t), funext (kernel_eq h hf t)]
  exact Kernel.integral_comp hi

/-- An exceptional set for the prefix trajectory costs at most twice its mass. -/
theorem prefix_error {x : Vec d} (hf : Measurable f) (hg : Measurable g)
    (hf' : ∀ y, |f y| ≤ 1) (hg' : ∀ y, |g y| ≤ 1)
    {Q : Set (Vec d)} (hQ : IsOpen Q) (hst : s ≤ t) (ha : 0 ≤ a)
    (he : ∀ y ∈ Q, |f y - g y| ≤ a) :
    |transition L s f x - transition L s g x| ≤
      a + 2 * (L x).toMeasure.real (survival Q t)ᶜ := by
  apply gaussian_integral_sub_le_exception _ (obs_integrable (L x) s hf hf')
    (obs_integrable (L x) s hg hg') (measurable_survival hQ t).compl ha (by norm_num)
  · intro w hw
    exact he _ (stays (notMem_compl_iff.mp hw) hst)
  · intro w _
    exact (abs_sub _ _).trans (by linarith [hf' (w s.toNNReal), hg' (w s.toNNReal)])

private theorem mean_diff {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {u v : Ω → ℝ} (hu : Integrable u μ) (hv : Integrable v μ)
    (he : ∀ x, |u x - v x| ≤ a) : |(∫ x, u x ∂μ) - ∫ x, v x ∂μ| ≤ a := by
  rw [← integral_sub hu hv, ← Real.norm_eq_abs]
  simpa only [probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => u x - v x) (C := a)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact he x))

/-- The same uniform approximation can be removed at both ends of a comparison. -/
theorem unsmooth {x : Vec d} {u b : ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf' : ∀ y, |f y| ≤ 1) (hg' : ∀ y, |g y| ≤ 1)
    (he : ∀ y, |f y - g y| ≤ a)
    (h : |transition L t g x - heat u g x| ≤ b) :
    |transition L t f x - heat u f x| ≤ b + 2*a := by
  have h₁ : |transition L t f x - transition L t g x| ≤ a :=
    mean_diff _ (obs_integrable (L x) t hf hf') (obs_integrable (L x) t hg hg')
      (fun w => he (w t.toNNReal))
  let μ := Measure.pi (fun _ : Fin d => gaussianReal 0 (2 * u.toNNReal))
  have hi (v : Vec d → ℝ) (hv : Measurable v) (hv' : ∀ y, |v y| ≤ 1) :
      Integrable (fun y => v (x + y)) μ :=
    Integrable.of_bound (hv.comp (by fun_prop : Measurable (fun y : Vec d => x+y))).aestronglyMeasurable
      1 (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hv' _)
  have h₂ : |heat u f x - heat u g x| ≤ a :=
    mean_diff μ (hi f hf hf') (hi g hg hg') (fun y => he (x+y))
  rw [abs_sub_comm] at h₂
  exact (abs_sub_le _ (transition L t g x) _).trans ((add_le_add h₁
    ((abs_sub_le _ (heat u g x) _).trans (add_le_add h h₂))).trans_eq (by ring))

end

end SpontaneousStochasticity.Sharp.Dyadic
