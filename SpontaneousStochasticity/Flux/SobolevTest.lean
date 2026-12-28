module

public import SpontaneousStochasticity.Trace.Density
public import Homogenization.Sobolev.PotentialSolenoidalL2
import Homogenization.Sobolev.PotentialSolenoidalL2Recovery
import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.WeakInteriorDQ.QuantCutoffLowerH1
import Homogenization.Book.Ch02.Dilation

/-!
# Sobolev testing of solenoidal fluxes

The compactly supported product of the potential and the cutoff is an
admissible zero-trace test on the unit cube.
-/

public section

namespace SpontaneousStochasticity.Flux

open Homogenization MeasureTheory
open scoped Pointwise

variable {d : ℕ}

local notation "Q₀" => openCube (0 : Vec d) 1

/-- Smooth distributional solenoidality extends to the cutoff times an
`H¹` potential, with the Sobolev product rule for the resulting test. -/
theorem exists_flux_sobolev_test {F : Vec d → Vec d}
    (hF : MemVectorL2 Q₀ F)
    (hdiv : ∀ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Q₀ →
      ∫ x in Q₀, vecDot (F x) (fun i => fderiv ℝ ψ x (basisVec i)) = 0)
    (u : H1Function Q₀) {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hc : HasCompactSupport χ) (hsub : tsupport χ ⊆ Q₀) :
    ∃ v : H10Function Q₀,
      v.toH1Function.toFun = (fun x => χ x * u x) ∧
      (v.toH1Function.grad =ᵐ[volume.restrict Q₀]
        fun x i => χ x * u.grad x i + u x * fderiv ℝ χ x (basisVec i)) ∧
      (∫ x in Q₀, vecDot (F x) (v.toH1Function.grad x)) = 0 := by
  have hQ := Trace.trace_openCube_domain (0 : Vec d) 1
  let : IsFiniteMeasure (volumeMeasureOn Q₀) := hQ.isFiniteMeasure_restrict_volume
  let v := u.mulContDiffHasCompactSupportToH10 hQ hχ hc hsub
  have hsol := IsSolenoidalOn.of_test_of_contDiff_of_memVectorL2 hF hQ.isOpen hdiv
  exact ⟨v, u.mulContDiffHasCompactSupportToH10_toFun hQ hχ hc hsub,
    WeakPoissonEquationOn.mulContDiffHasCompactSupportToH10_grad_ae u hQ hχ hc hsub,
    hsol v⟩

/-- Solenoidality on the dilated cube gives the zero pairing with the
cutoff times the rescaled potential on the unit cube. -/
theorem exists_flux_rescaled_test {F : Vec d → Vec d} {R : ℝ} (hR : 0 < R)
    (hF : IsSolenoidalOn (R • Q₀) F)
    (u : H1Function Q₀) {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hc : HasCompactSupport χ) (hsub : tsupport χ ⊆ Q₀) :
    ∃ v : H10Function Q₀,
      v.toH1Function.toFun = (fun x => χ x * u x) ∧
      (v.toH1Function.grad =ᵐ[volume.restrict Q₀]
        fun x i => χ x * u.grad x i + u x * fderiv ℝ χ x (basisVec i)) ∧
      (∫ x in Q₀, vecDot (F (R • x)) (v.toH1Function.grad x)) = 0 := by
  have hQ := Trace.trace_openCube_domain (0 : Vec d) 1
  let v := u.mulContDiffHasCompactSupportToH10 hQ hχ hc hsub
  exact ⟨v, u.mulContDiffHasCompactSupportToH10_toFun hQ hχ hc hsub,
    WeakPoissonEquationOn.mulContDiffHasCompactSupportToH10_grad_ae u hQ hχ hc hsub,
    (Homogenization.Book.Ch02.IsSolenoidalOn.undilateSet hR rfl hF) v⟩

end SpontaneousStochasticity.Flux
