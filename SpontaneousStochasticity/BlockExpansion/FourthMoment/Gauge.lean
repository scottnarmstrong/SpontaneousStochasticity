module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Moments
import all SpontaneousStochasticity.Blocksetup.ContractionShells
import all SpontaneousStochasticity.Blocks.DerivativeMoments
import SpontaneousStochasticity.Shell.SampleSpace
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # The new-shell multiplier in the local pairing estimate -/

public section

namespace SpontaneousStochasticity.BlockExpansion.FourthMoment

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section3.Provider.Stream
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The derivative weights may be fixed at the cutoff while the observation
window varies. The gauge is measurable in the raw upper shell σ-algebra. -/
theorem derivativeSize_upper (hP : ShellLaw d γ cstar P) (ν : Set.Ioi (0 : ℝ))
    (m h j : ℤ) (z : Vec d) :
    @Measurable _ _ (Shell.upperSigma m) _ (derivativeSize hP ν m h (cube z j)) := by
  let : MeasurableSpace (ShellSequence d) := Shell.upperSigma m
  let c : ℝ := (effectiveDiffusivity P hP m ν : ℝ)⁻¹
  let J (ω : ShellSequence d) := ShellField.scale c (shellIncrement ω m (m + h))
  have hJ : Measurable J := by
    refine Shell.measurable_shellField_iff_eval.2 fun x => ?_
    have hf (ω : ShellSequence d) : J ω x = c • ∑ k ∈ Finset.Ioc m (m + h), ω k x := by
      unfold J
      rw [ShellField.scale_apply]
      rfl
    simp_rw [hf]
    let : MeasurableAdd₂ (Mat d) := inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))
    refine (continuous_const_smul c : Continuous (fun A : Mat d => c • A)).measurable.comp
      (Finset.measurable_sum _ fun k hk => ?_)
    let p : Set.Ioi m × (Set.univ : Set (Vec d)) :=
      (⟨k, (Finset.mem_Ioc.mp hk).1⟩, ⟨x, Set.mem_univ _⟩)
    let e : ShellSequence d → (Set.Ioi m × (Set.univ : Set (Vec d)) → Mat d) :=
      fun ω q => ω q.1 q.2
    exact (measurable_pi_apply (X := fun _ => Mat d) p).comp (comap_measurable e)
  have he (ω : ShellSequence d) : increment hP ν m h ω = (J ω : Vec d → Mat d) := by
    funext x
    unfold J
    change c • finiteShellIncrement ω (m + 0) (m + h) x = _
    rw [ShellField.scale_apply, shellIncrement_apply, add_zero]
  unfold derivativeSize cube
  simp_rw [he, Blocksetup.blocksetup_shell_gauge_eq]
  exact (measurable_const.mul
    ((measurable_const.mul ((Blocks.measurable_shellField_deriv_sup j z).comp hJ)).add
      (measurable_const.mul
        ((Blocks.measurable_shellField_secondDeriv_sup j z).comp hJ)))).ennreal_ofReal

/-- Fourth norms of nonnegative observables in terms of their fourth integrals. -/
theorem norm_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ≥0∞} (hX : Measurable X) :
    eLpNorm X 4 μ = (∫⁻ ω, X ω ^ 4 ∂μ) ^ (1 / 4 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    hX.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, enorm_eq_self, ENNReal.rpow_ofNat]

/-- At each center the fourth norm of a weighted score factors exactly. -/
theorem separated_norm (hP : ShellLaw d γ cstar P) {m : ℤ} {V : Set (Vec d)}
    {X H : ShellSequence d → ℝ≥0∞}
    (hX : @Measurable _ _ (Shell.lowerSigma m V) _ X)
    (hH : @Measurable _ _ (Shell.upperSigma m) _ H) :
    eLpNorm (fun ω => H ω * X ω) 4 P.toMeasure =
      eLpNorm H 4 P.toMeasure * eLpNorm X 4 P.toMeasure := by
  have hx := hX.mono (Shell.restrictionSigma_le_ambient _ _) le_rfl
  have hh := hH.mono (Shell.restrictionSigma_le_ambient _ _) le_rfl
  have hl := hX.mono (Shell.restrictionSigma_mono le_rfl (Set.subset_univ V)) le_rfl
  rw [norm_four (X := fun ω => H ω * X ω) (hh.mul hx), norm_four hh, norm_four hx]
  simp_rw [mul_pow]
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
    (Shell.restrictionSigma_le_ambient _ _) (Shell.restrictionSigma_le_ambient _ _)
    (Shell.indep_lowerSigma_upperSigma hP m).symm (hH.pow_const (4 : ℕ)) (hl.pow_const (4 : ℕ)),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]

/-- The nonconstant part of the quadratic weight. -/
@[expose] noncomputable def excess (t : ℝ≥0∞) := t + t + t ^ 2

/-- The fourth norm of the excess is of order the square root of the disorder. -/
theorem excess_bound {H : ShellSequence d → ℝ≥0∞} (hH : Measurable H)
    {K : ℝ} (hK : 0 < K) (hg : 0 < γ) (hg1 : γ ≤ 1)
    (h4 : Moment P 4 (K * Real.sqrt (4 * γ)) H)
    (h8 : Moment P 8 (K * Real.sqrt (8 * γ)) H) :
    eLpNorm (fun ω => excess (H ω)) 4 P.toMeasure ≤
      ENNReal.ofReal ((4 * K + 8 * K ^ 2) * Real.sqrt γ) := by
  unfold Moment at h4 h8
  norm_num at h4 h8
  have he := eLpNorm_enorm_rpow (μ := P.toMeasure) (p := 4) (q := 2) H
    hH.aestronglyMeasurable (by norm_num)
  norm_num only [enorm_eq_self, ENNReal.rpow_ofNat, ENNReal.ofReal_ofNat,
    show (4 : ℝ≥0∞) * 2 = 8 by norm_num] at he
  change eLpNorm (H + H + fun ω => H ω ^ 2) 4 P.toMeasure ≤ _
  refine (eLpNorm_add_le (by norm_num)).trans
    ((add_le_add ((eLpNorm_add_le (by norm_num)).trans (add_le_add h4 h4))
      (he.trans_le (pow_le_pow_left' h8 2))).trans ?_)
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hg.le]
  have hgs := Real.le_sqrt_of_sq_le (show γ ^ 2 ≤ γ by nlinarith only [hg, hg1])
  linarith only [mul_le_mul_of_nonneg_left hgs (sq_nonneg K)]

end SpontaneousStochasticity.BlockExpansion.FourthMoment
