module

public import Mathlib.Analysis.Distribution.Sobolev
import SpontaneousStochasticity.CurrentOperatorLimit.FourierGradient
import SpontaneousStochasticity.Domain.CubeSubcritical
import SpontaneousStochasticity.Domain.Interpolation

/-! # The subcritical potential norm from the derivative representatives -/

public section

namespace SpontaneousStochasticity.Domain

open Filter Metric LineDeriv MeasureTheory TemperedDistribution
open scoped ENNReal SchwartzMap Topology

variable {d : ℕ}

private theorem domain_derivative_bessel_commute (s : ℝ) (m : (EuclideanSpace ℝ (Fin d))) (w : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    lineDerivOp m (besselPotential _ ℂ s w) = besselPotential _ ℂ s (lineDerivOp m w) := by
  simp only [lineDeriv_eq_fourierMultiplierCLM, besselPotential,
    ContinuousLinearMap.map_smul_of_tower]
  rw [fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) (by fun_prop),
    fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) (by fun_prop)]
  rw [mul_comm (fun x : (EuclideanSpace ℝ (Fin d)) => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (s / 2)))
    (fun x : (EuclideanSpace ℝ (Fin d)) => Complex.ofReal (inner ℝ x m))]

/-- Recover the potential's positive Bessel bound from its L² norm and
the negative Bessel bounds of its coordinate derivatives. -/
theorem domain_potential_bessel_le {θ : ℝ} (hθ : 0 ≤ θ) (w : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) (D : Fin d → (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume))
    (hD : ∀ i, besselPotential _ ℂ (-θ) (lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) i 1) (Lp.toTemperedDistributionCLM ℂ volume 2 w)) = Lp.toTemperedDistributionCLM ℂ volume 2 (D i)) :
    ∃ V : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume), besselPotential _ ℂ (1 - θ) (Lp.toTemperedDistributionCLM ℂ volume 2 w) = Lp.toTemperedDistributionCLM ℂ volume 2 V ∧
      ‖V‖ ≤ ‖w‖ + Real.sqrt (∑ i, ‖D i‖ ^ 2) := by
  have hw : besselPotential _ ℂ 0 (Lp.toTemperedDistributionCLM ℂ volume 2 w) = Lp.toTemperedDistributionCLM ℂ volume 2 w := by rw [besselPotential_zero, ContinuousLinearMap.id_apply]
  obtain ⟨v, hv, hvw⟩ := domain_lower_bessel_gradient (neg_nonpos.mpr hθ) hw
  have hDv (i : Fin d) : lineDerivOp (EuclideanSpace.basisFun (Fin d) ℝ i)
      (Lp.toTemperedDistributionCLM ℂ volume 2 v) = Lp.toTemperedDistributionCLM ℂ volume 2 (D i) := by
    change besselPotential _ ℂ (-θ) (Lp.toTemperedDistributionCLM ℂ volume 2 w) = Lp.toTemperedDistributionCLM ℂ volume 2 v at hv
    rw [← hv, domain_derivative_bessel_commute, EuclideanSpace.basisFun_apply]
    exact hD i
  have hD₀ (i : Fin d) : besselPotential _ ℂ ((1 : ℝ) - 1) (Lp.toTemperedDistributionCLM ℂ volume 2 (D i)) = Lp.toTemperedDistributionCLM ℂ volume 2 (D i) := by
    rw [sub_self, besselPotential_zero, ContinuousLinearMap.id_apply]
  obtain ⟨u, hu, hnorm⟩ := CurrentOperatorLimit.exists_besselPotential_norm_le_of_gradient
    (EuclideanSpace.basisFun (Fin d) ℝ) le_rfl v D hDv D hD₀ (fun i => ‖D i‖) (fun _ => le_rfl)
  change besselPotential _ ℂ (-θ) (Lp.toTemperedDistributionCLM ℂ volume 2 w) = Lp.toTemperedDistributionCLM ℂ volume 2 v at hv
  change besselPotential _ ℂ 1 (Lp.toTemperedDistributionCLM ℂ volume 2 v) = Lp.toTemperedDistributionCLM ℂ volume 2 u at hu
  rw [← hv, besselPotential_besselPotential_apply, add_comm (-θ) 1] at hu
  exact ⟨u, hu, hnorm.trans (add_le_add hvw le_rfl)⟩

/-- Step 2's interpolation on a sequence whose negative Bessel derivative
representatives and potentials are uniformly bounded. -/
theorem domain_potential_tendsto_Htheta {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2)
    (w : ℕ → (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) (w₀ : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) (hw : Tendsto w atTop (𝓝 w₀))
    (D : ℕ → Fin d → (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) (D₀ : Fin d → (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume))
    (hD : ∀ n i, besselPotential _ ℂ (-θ) (lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) i 1) (Lp.toTemperedDistributionCLM ℂ volume 2 (w n))) = Lp.toTemperedDistributionCLM ℂ volume 2 (D n i))
    (hD₀ : ∀ i, besselPotential _ ℂ (-θ) (lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) i 1) (Lp.toTemperedDistributionCLM ℂ volume 2 w₀)) = Lp.toTemperedDistributionCLM ℂ volume 2 (D₀ i))
    (C : ℝ) (hC : ∀ n i, ‖D n i‖ ≤ C) :
    ∃ (V : ℕ → (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) (V₀ : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)), (∀ n, besselPotential _ ℂ θ (Lp.toTemperedDistributionCLM ℂ volume 2 (w n)) = Lp.toTemperedDistributionCLM ℂ volume 2 (V n)) ∧
      besselPotential _ ℂ θ (Lp.toTemperedDistributionCLM ℂ volume 2 w₀) = Lp.toTemperedDistributionCLM ℂ volume 2 V₀ ∧ Tendsto V atTop (𝓝 V₀) := by
  choose v hv hvn using fun n => domain_potential_bessel_le hθ.le (w n) (D n) (hD n)
  obtain ⟨v₀, hv₀, _⟩ := domain_potential_bessel_le hθ.le w₀ D₀ hD₀
  obtain ⟨M, hM⟩ := (isBounded_range_of_tendsto w hw).exists_norm_le
  refine domain_tendsto_local_Htheta hθ hθ' w v w₀ v₀ hw hv hv₀
    (M + Real.sqrt (∑ _ : Fin d, C ^ 2)) (fun n => (hvn n).trans ?_)
  exact add_le_add (hM _ (Set.mem_range_self n)) (Real.sqrt_le_sqrt
    (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hC n i) _))

end SpontaneousStochasticity.Domain
