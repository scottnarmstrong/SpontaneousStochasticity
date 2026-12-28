module

public import SpontaneousStochasticity.TranslationSpectral.BoundedCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Strong convergence of bounded frequency multipliers

Pointwise convergence of uniformly bounded symbols gives convergence in
the ambient Hilbert norm on each fixed vector, by the scalar spectral
norm formula and dominated convergence.
-/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory Filter TranslationSpectral
open scoped ENNReal Topology

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Dominated convergence for a bounded sequence of Borel multipliers. -/
theorem tendsto_unitaryBoundedMultiplier_of_bounded_ae
    (U : E → H ≃ₗᵢ[ℂ] H)
    (hzero : ∀ f, U 0 f = f) (hadd : ∀ x y f, U (x + y) f = U x (U y f))
    (hcont : ∀ f, Continuous fun x => U x f)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (a : ι → E → ℂ) (ha : ∀ n, Measurable (a n)) (b : E → ℂ) (hb : Measurable b)
    {M : ℝ} (haM : ∀ n ξ, ‖a n ξ‖ ≤ M) (hbM : ∀ ξ, ‖b ξ‖ ≤ M) (f : H)
    (ht : ∀ᵐ ξ ∂(unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure E),
      Tendsto (fun n => a n ξ) l (𝓝 (b ξ))) :
    Tendsto (fun n => unitaryBoundedMultiplier U hzero hadd hcont (a n) (ha n) (haM n) f) l
      (𝓝 (unitaryBoundedMultiplier U hzero hadd hcont b hb hbM f)) := by
  let μ : Measure E := unitaryCoefficientMeasure U hzero hadd f (hcont f)
  let A (n : ι) := unitaryBoundedMultiplier U hzero hadd hcont (a n) (ha n) (haM n) f
  let B := unitaryBoundedMultiplier U hzero hadd hcont b hb hbM f
  change Tendsto A l (𝓝 B)
  have hnorm (n : ι) : ‖A n - B‖ ^ 2 = ∫ ξ, ‖a n ξ - b ξ‖ ^ 2 ∂μ := by
    have h₁ : MemLp (a n) 2 μ := MemLp.of_bound (ha n).aestronglyMeasurable M (ae_of_all _ (haM n))
    have h₂ : MemLp b 2 μ := MemLp.of_bound hb.aestronglyMeasurable M (ae_of_all _ hbM)
    have h : A n - B = unitarySpectralApply U hzero hadd hcont f (a n - b) (h₁.sub h₂) := by
      dsimp only [A, B]
      rw [unitaryBoundedMultiplier_apply _ _ _ _ _ _ _ f h₁,
        unitaryBoundedMultiplier_apply _ _ _ _ _ _ _ f h₂, unitarySpectralApply,
        unitarySpectralApply, unitarySpectralApply, ← map_sub, MemLp.toLp_sub]
    rw [h, norm_sq_unitarySpectralApply]
    rfl
  have hlim : Tendsto (fun n => ∫ ξ, ‖a n ξ - b ξ‖ ^ 2 ∂μ) l (𝓝 0) := by
    rw [← integral_zero (α := E) (G := ℝ) (μ := μ)]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (2 * M) ^ 2)
    · exact Eventually.of_forall fun n => (((ha n).sub hb).norm.pow_const 2).aestronglyMeasurable
    · exact Eventually.of_forall fun n => ae_of_all _ fun ξ => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        gcongr
        exact (norm_sub_le _ _).trans ((add_le_add (haM n ξ) (hbM ξ)).trans_eq (two_mul _).symm)
    · exact integrable_const _
    · filter_upwards [ht] with ξ hξ
      simpa only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        (hξ.sub (tendsto_const_nhds (x := b ξ))).norm.pow 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hroot := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp
    (hlim.congr fun n => (hnorm n).symm)
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_zero] using hroot

end SpontaneousStochasticity.Riesz
