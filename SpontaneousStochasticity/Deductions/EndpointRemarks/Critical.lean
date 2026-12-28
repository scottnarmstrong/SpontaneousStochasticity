module

public import SpontaneousStochasticity.Deductions.Commutator.Main
public import SpontaneousStochasticity.Deductions.InterfacesRemarks
public import SpontaneousStochasticity.Endpoint.MollifierDerivative
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import SpontaneousStochasticity.Endpoint.DyadicPieces
public import SpontaneousStochasticity.Endpoint.ModulusHolder
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import SpontaneousStochasticity.Deductions.Domain.Endpoint
import SpontaneousStochasticity.Deductions.EndpointRemarks.Pairing

/-! # Summability of the localized endpoint commutators -/

public section

namespace SpontaneousStochasticity.Deductions.EndpointRemarks

open Endpoint Filter Homogenization Interfaces.Domain MeasureTheory TopologicalSpace
open scoped SchwartzMap Distributions ENNReal

variable {d : ℕ} {γ : ℝ} {G U : Opens (Vec d)}

/-- The harmonic-weighted absolute commutator integrals are summable
under the logarithmic Fourier condition. -/
theorem critical_commutator
    (h10 : type_of% (@Commutator.exists_endpoint_commutator_sum))
    (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ) (hUG : U ≤ G)
    (u : Vec d → ℝ) (hu : LocalEndpoint γ U u)
    (χ : 𝓓(U, ℝ)) (η : 𝓓(G, ℝ)) (hχη : tsupport (⇑χ) ⊆ interior {x | η x = 1})
    (J : Fin d → 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))
    (hJ : isLocalizedDomainFlux (3 * γ / 4) (anchoredStream hg k) u η J) :
    Summable (fun n => |domainCommutatorIntegral (anchoredStream hg k) u χ η J n| /
      (1 + (n : ℝ))) := by
  obtain ⟨_, _, _, _, _, _, heq, F, H, hf, hh, hsum, heInt⟩ :=
    Deductions.Domain.endpoint_commutator_localize h10 hg k hUG u hu χ η hχη J hJ
  obtain ⟨C, hC⟩ := χ.hasCompactSupport.exists_bound_of_continuous χ.continuous
  let M := max C 0
  let I := fun n => ∫ x : EuclideanSpace ℝ (Fin d), χ (WithLp.ofLp x) *
    vecDot (fun i => (F n x i).re) (fun i => (H n x i).re)
  have hI : Summable (fun n => |I n| / (1 + (n : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun n => div_nonneg (abs_nonneg _) (by positivity))
      (fun n => ?_) (hsum.mul_left M)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (abs_integral_commutator_le (fun x => χ (WithLp.ofLp x)) M (le_max_right ..)
        (fun x => (hC (WithLp.ofLp x)).trans (le_max_left ..)) (F n) (H n) (hf n) (hh n))
      (by positivity)
  exact hI.congr_atTop (heq.mono fun n hn => by dsimp only; rw [hn, heInt n])

end SpontaneousStochasticity.Deductions.EndpointRemarks
