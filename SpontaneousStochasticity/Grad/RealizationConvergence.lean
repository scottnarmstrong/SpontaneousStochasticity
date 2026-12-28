module

public import SpontaneousStochasticity.Grad.Realization
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Local convergence of stationary realizations

A sequence of stationary vectors with summable squared errors in sample
(L^2) has convergent spatial (L^2) slices on each finite window.
-/

public section

namespace SpontaneousStochasticity.Grad

open Filter Homogenization MeasureTheory
open scoped ENNReal Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem sq_eLpNorm_eq_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ (2 : ℕ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂μ := by
  simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] using
    (eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hf)

private theorem measurable_realization_sq_error
    (u v : Lp E 2 P.toMeasure) :
    Measurable (fun p : ShellSequence d × Vec d =>
      ‖shellRealization u p.1 p.2 - shellRealization v p.1 p.2‖ₑ ^ (2 : ℕ)) :=
  ((measurable_shellRealization (Lp.stronglyMeasurable u).measurable).sub
    (measurable_shellRealization (Lp.stronglyMeasurable v).measurable)).enorm.pow_const _

/-- Summably accurate sample-space approximants converge spatially in (L^2)
for almost every realization, for any fixed finite spatial measure. -/
theorem ae_tendsto_shellRealization_L2 (hP : ShellLaw d gamma cstar P)
    (u : Lp E 2 P.toMeasure) (v : ℕ → Lp E 2 P.toMeasure)
    (hseries : (∑' n, edist (v n) u ^ (2 : ℕ)) ≠ ∞)
    (η : Measure (Vec d)) [IsFiniteMeasure η] :
    ∀ᵐ ω ∂P.toMeasure, ∃ (hu : MemLp (shellRealization u ω) 2 η)
        (hv : ∀ n, MemLp (shellRealization (v n) ω) 2 η),
      Tendsto (fun n => (hv n).toLp (shellRealization (v n) ω)) atTop
        (𝓝 (hu.toLp (shellRealization u ω))) := by
  let error (n : ℕ) (ω : ShellSequence d) := ∫⁻ x,
    ‖shellRealization (v n) ω x - shellRealization u ω x‖ₑ ^ (2 : ℕ) ∂η
  have he (n : ℕ) : Measurable (error n) :=
    (measurable_realization_sq_error (v n) u).lintegral_prod_right'
  have heq (n : ℕ) : ∫⁻ ω, error n ω ∂P.toMeasure =
      η Set.univ * edist (v n) u ^ (2 : ℕ) := by
    let T := Function.uncurry (shellRealization (id : ShellSequence d → _))
    let g (ω : ShellSequence d) := ‖v n ω - u ω‖ₑ ^ (2 : ℕ)
    have hT : Measurable T := measurable_shellRealization measurable_id
    have hg : Measurable g := (((Lp.stronglyMeasurable (v n)).measurable.sub
      (Lp.stronglyMeasurable u).measurable).enorm.pow_const _)
    change (∫⁻ ω, error n ω ∂P.toMeasure) = _
    rw [← lintegral_prod _ (measurable_realization_sq_error (v n) u).aemeasurable]
    change (∫⁻ p, g (T p) ∂(P.toMeasure.prod η)) = _
    rw [← lintegral_map hg hT, map_shell_shift_prod hP η, lintegral_smul_measure, smul_eq_mul,
      Lp.edist_def, sq_eLpNorm_eq_lintegral ((Lp.aestronglyMeasurable (v n)).sub
        (Lp.aestronglyMeasurable u))]
    rfl
  have hf : ∀ᵐ ω ∂P.toMeasure, (∑' n, error n ω) < ∞ := by
    apply ae_lt_top (Measurable.tsum he)
    rw [lintegral_tsum (fun n => (he n).aemeasurable)]
    simp_rw [heq]
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (measure_ne_top η _) hseries
  have hmu := ae_memLp_two_shellRealization hP (Lp.stronglyMeasurable u).measurable (Lp.memLp u) η
  have hmv : ∀ᵐ ω ∂P.toMeasure, ∀ n, MemLp (shellRealization (v n) ω) 2 η :=
    ae_all_iff.2 fun n => ae_memLp_two_shellRealization hP
      (Lp.stronglyMeasurable (v n)).measurable (Lp.memLp (v n)) η
  filter_upwards [hf, hmu, hmv] with ω hω hu hv
  refine ⟨hu, hv, ?_⟩
  have ht := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  apply EMetric.tendsto_nhds.2
  intro ε hε
  have hevent := (tendsto_order.1 ht).2 (ε ^ (2 : ℕ)) (pos_iff_ne_zero.mpr (pow_ne_zero _ hε.ne'))
  filter_upwards [hevent] with n hn
  have hdist : edist ((hv n).toLp (shellRealization (v n) ω))
      (hu.toLp (shellRealization u ω)) ^ (2 : ℕ) = error n ω := by
    rw [Lp.edist_def, eLpNorm_congr_ae ((hv n).coeFn_toLp.sub hu.coeFn_toLp)]
    exact sq_eLpNorm_eq_lintegral ((hv n).sub hu).aestronglyMeasurable
  rw [← hdist] at hn
  exact lt_of_not_ge (fun h => (not_le_of_gt hn) (pow_le_pow_left' h 2))

end SpontaneousStochasticity.Grad
