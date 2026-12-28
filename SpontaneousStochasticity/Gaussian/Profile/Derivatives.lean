module

public import SpontaneousStochasticity.Gaussian.Profile.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.Algebra.Group.ContinuousDiv

/-! # The mixed derivative of a profile and its translates in Lebesgue `L²` -/

public section

namespace SpontaneousStochasticity.Gaussian

open Homogenization MeasureTheory Function Set
open scoped ContDiff

/-- The derivative `∂₁⋯∂_d psi`, evaluated in the coordinate directions. -/
@[expose] noncomputable def profileMixedDerivative {d : ℕ} (psi : Vec d → ℝ) (x : Vec d) : ℝ :=
  iteratedFDeriv ℝ d psi x (fun i => Pi.single i 1)

/-- The mixed derivative of a smooth profile is smooth. -/
theorem contDiff_profileMixedDerivative {d : ℕ} {psi : Vec d → ℝ} (h : ContDiff ℝ ∞ psi) :
    ContDiff ℝ ∞ (profileMixedDerivative psi) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin d => Vec d) ℝ
    (fun i => Pi.single i 1)).contDiff.comp (h.iteratedFDeriv_right (by simp))

/-- The mixed derivative is supported inside the closed support of the profile. -/
theorem tsupport_profileMixedDerivative_subset {d : ℕ} (psi : Vec d → ℝ) :
    tsupport (profileMixedDerivative psi) ⊆ tsupport psi := by
  apply closure_minimal _ (isClosed_tsupport psi)
  intro x hx
  apply support_iteratedFDeriv_subset (𝕜 := ℝ) (f := psi) d
  intro hz
  exact hx (show iteratedFDeriv ℝ d psi x (fun i => Pi.single i 1) = 0 by rw [hz]; rfl)

/-- The mixed derivative of a compactly supported profile has compact support. -/
theorem hasCompactSupport_profileMixedDerivative {d : ℕ} {psi : Vec d → ℝ}
    (h : HasCompactSupport psi) : HasCompactSupport (profileMixedDerivative psi) :=
  h.of_isClosed_subset (isClosed_tsupport _) (tsupport_profileMixedDerivative_subset psi)

theorem memLp_shellProfile_sub {d : ℕ} {psi : Vec d → ℝ} (h : IsShellProfile d psi) (x : Vec d) :
    MemLp (fun u => psi (x - u)) 2 (volume : Measure (Vec d)) :=
  (h.smooth.continuous.comp (continuous_const.sub continuous_id)).memLp_of_hasCompactSupport
    ((hasCompactSupport_shellProfile h).comp_homeomorph (Homeomorph.subLeft x))

/-- The translated, reflected test profile `u ↦ psi(x - u)` as an `L²` vector. -/
@[expose] noncomputable def profileTranslateLp {d : ℕ} {psi : Vec d → ℝ}
    (h : IsShellProfile d psi) (x : Vec d) : Lp ℝ 2 (volume : Measure (Vec d)) :=
  (memLp_shellProfile_sub h x).toLp (fun u => psi (x - u))

theorem profileTranslateLp_coeFn {d : ℕ} {psi : Vec d → ℝ} (h : IsShellProfile d psi) (x : Vec d) :
    profileTranslateLp h x =ᵐ[volume] fun u => psi (x - u) :=
  (memLp_shellProfile_sub h x).coeFn_toLp

end SpontaneousStochasticity.Gaussian
