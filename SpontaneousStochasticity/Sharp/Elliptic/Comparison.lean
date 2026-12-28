module

public import SpontaneousStochasticity.Sharp.Interfaces
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolution
public import Algsuperdiff.Section4.Support.Dirichlet
import SpontaneousStochasticity.Sharp.Interfaces
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolution
import SpontaneousStochasticity.Viscous.Stopped.ZeroBoundary
import SpontaneousStochasticity.Brown.Mollification
import SpontaneousStochasticity.Resolvent.Killed.FluxTests
import SpontaneousStochasticity.Brown.Forcing
import SpontaneousStochasticity.Viscous.Exist.Representative
import Algsuperdiff.Section5.Support.ComparatorComparison

/-! # The uniform elliptic comparison on smooth test functions -/

public section

namespace SpontaneousStochasticity.Sharp.Elliptic

open Homogenization MeasureTheory Set Viscous DivergenceFormProcess.Form
open Homogenization.Book.Ch02 Algsuperdiff.Section4.Support Algsuperdiff.Section5.Support
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ}

/-- The essential supremum estimate bounds the difference almost everywhere. -/
theorem ae_abs_sub_le_of_weighted_eLpNorm {Q : Set (Vec d)} {f g : Vec d → ℝ}
    (hm : AEStronglyMeasurable (fun x => f x - g x) (volume.restrict Q))
    {s B : ℝ} (hs : 0 < s) (hB : 0 ≤ B)
    (h : ENNReal.ofReal s * eLpNorm (fun x => f x - g x) ⊤ (volume.restrict Q) ≤
      ENNReal.ofReal B) :
    ∀ᵐ x ∂volume.restrict Q, |f x - g x| ≤ B / s := by
  rw [eLpNorm_exponent_top hm] at h
  filter_upwards [ae_le_eLpNormEssSup (f := fun x => f x - g x) (μ := volume.restrict Q)]
    with x hx
  rw [Real.enorm_eq_ofReal_abs] at hx
  have hprod := (mul_le_mul_of_nonneg_left hx (zero_le (a := ENNReal.ofReal s))).trans h
  rw [← ENNReal.ofReal_mul hs.le] at hprod
  exact (le_div_iff₀ hs).mpr
    (by simpa only [mul_comm] using (ENNReal.ofReal_le_ofReal_iff hB).mp hprod)

/-- The comparison estimate, simultaneous over all half-Hölder divergence loads. -/
@[expose] def comparisonAt {γ : ℝ} (hg : 0 < γ ∧ γ ≤ 1 / 32)
    (j : OmegaReg d γ) (m : ℤ) (ν : Ioi (0 : ℝ)) (s E : ℝ) : Prop :=
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ m)
  ∀ (g : Vec d → Vec d) (K : ℝ), 0 ≤ K →
    (∀ x ∈ Q, ∀ y ∈ Q, vecNorm (g x - g y) ≤ K * Real.sqrt (vecNorm (x - y))) →
    ∀ (u v : H10Function Q),
      IsDivFormWeakSolutionOn (fun x => ν.1 • (1 : Mat d) + anchoredStream hg j x)
        Q u.toH1Function g →
      IsDivFormWeakSolutionOn (fun _ => s • (1 : Mat d)) Q v.toH1Function g →
      ENNReal.ofReal ((3 : ℝ) ^ (-(m : ℝ))) *
        eLpNorm (fun x => u.toH1Function.toFun x - v.toH1Function.toFun x)
          ⊤ (volume.restrict Q) ≤
        ENNReal.ofReal (E * s⁻¹ * (3 : ℝ) ^ ((m : ℝ) / 2) * K)

end SpontaneousStochasticity.Sharp.Elliptic
