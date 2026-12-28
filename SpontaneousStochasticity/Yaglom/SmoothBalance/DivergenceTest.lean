module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Compact tests and coordinate integration by parts for the two weak divergences. -/

public section

namespace SpontaneousStochasticity.Yaglom

open MeasureTheory MeasureTheory.Measure Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [IsAddHaarMeasure μ]

omit [FiniteDimensional ℝ E] in
private theorem balance_integrable_compact_clm {F : E → E} (hF : Continuous F)
    {A : E → E →L[ℝ] ℝ} (hA : Continuous A) (hc : HasCompactSupport A) :
    Integrable (fun x => A x (F x)) μ := by
  apply (hA.clm_apply hF).integrable_of_hasCompactSupport
  apply hc.mono
  intro x hx hz
  exact hx (by simp only [hz, zero_apply])

omit [FiniteDimensional ℝ E] in
theorem balance_test_integrable {F : E → E} {g ψ : E → ℝ}
    (hF : Continuous F) (hg : Continuous g) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hc : HasCompactSupport ψ) :
    Integrable (fun x => g x * ψ x) μ ∧ Integrable (fun x => fderiv ℝ ψ x (F x)) μ :=
  ⟨(hg.mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_left,
    balance_integrable_compact_clm hF (hψ.continuous_fderiv (by simp)) (hc.fderiv (𝕜 := ℝ))⟩

/-- Integration by parts in a finite coordinate expansion of a vector field. -/
theorem balance_sum_integration_by_parts {ι : Type*} [Fintype ι]
    (b : ι → E) (F : ι → E → ℝ) (G : ι → E → ℝ)
    (hF : ∀ i, Continuous (F i)) (hG : ∀ i, Continuous (G i))
    (hder : ∀ i x, HasDerivAt (fun t : ℝ => F i (x + t • b i)) (G i x) 0)
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    (∫ x, (∑ i, G i x) * ψ x ∂μ) =
      -(∫ x, fderiv ℝ ψ x (∑ i, F i x • b i) ∂μ) := by
  let ψ' (i : ι) (x : E) := fderiv ℝ ψ x (b i)
  have hcψ' (i : ι) : Continuous (ψ' i) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψc' (i : ι) : HasCompactSupport (ψ' i) := hc.fderiv_apply (𝕜 := ℝ) (b i)
  have hleft (i : ι) : Integrable (fun x => G i x * ψ x) μ :=
    ((hG i).mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hright (i : ι) : Integrable (fun x => F i x * ψ' i x) μ :=
    ((hF i).mul (hcψ' i)).integrable_of_hasCompactSupport (hψc' i).mul_left
  have hibp (i : ι) :
      (∫ x, F i x * ψ' i x ∂μ) = -(∫ x, G i x * ψ x ∂μ) := by
    exact integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.mul ℝ ℝ) (v := b i) (hleft i) (hright i)
      (((hF i).mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_left)
      (fun x _ => hder i x)
      (fun x _ => (hψ.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt (b i))
  have hsum (x : E) : fderiv ℝ ψ x (∑ i, F i x • b i) = ∑ i, F i x * ψ' i x := by
    simp only [_root_.map_sum, map_smul, smul_eq_mul, ψ']
  simp_rw [Finset.sum_mul, hsum]
  rw [integral_finsetSum _ (fun i _ => hleft i), integral_finsetSum _ (fun i _ => hright i)]
  simp only [hibp, Finset.sum_neg_distrib, neg_neg]

end SpontaneousStochasticity.Yaglom
