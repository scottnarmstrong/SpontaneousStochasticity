module

public import Homogenization.Sobolev.H1.Definitions
import Homogenization.Sobolev.H1.BasicLemmas
import Homogenization.Sobolev.W1p.ZeroExtensionGraph

/-! # Restriction of the zero extension with a prescribed value representative -/

public section

namespace SpontaneousStochasticity.UniformRates.LevelEnergy

open Homogenization MeasureTheory Set

variable {d : ℕ} {Q W : Set (Vec d)}

/-- Both the values and the gradients can be taken to vanish pointwise
off the domain, simultaneously for all levels. -/
theorem exists_extension (hQ : MeasurableSet Q) (hW : IsOpen W)
    (u : H10Function Q) {f : Vec d → ℝ} (hf : f =ᵐ[volume.restrict Q] u.toH1Function.toFun) :
    ∃ v : H1Function W, v.toFun = Q.indicator f ∧ v.grad = Q.indicator u.toH1Function.grad := by
  have he : Q.indicator f =ᵐ[volume] u.zeroExtension :=
    (ae_eq_restrict_iff_indicator_ae_eq hQ).mp hf
  have hm := u.memLp_zeroExtension hQ u.toH1Function.memL2
  have hg := u.gradMemLp_zeroExtensionGrad (p := 2) hQ u.toH1Function.gradMemL2
  have hw := (u.hasWeakGradientOn_univ_zeroExtension hQ).restrict hW (subset_univ W)
  refine ⟨{ toFun := Q.indicator f
            grad := u.zeroExtensionGrad
            memL2 := (hm.ae_eq he.symm).restrict W
            gradMemL2 := gradMemL2On_mono (subset_univ W) hg
            hasWeakGradient := ?_ }, rfl, rfl⟩
  intro i φ hφ hc hs
  rw [← hw i φ hφ hc hs]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae he] with x hx
  rw [hx]

end SpontaneousStochasticity.UniformRates.LevelEnergy
