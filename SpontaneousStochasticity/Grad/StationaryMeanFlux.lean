module

public import SpontaneousStochasticity.Grad.StationaryFluxResponse
public import SpontaneousStochasticity.Grad.MeanDefect
public import SpontaneousStochasticity.Grad.AdjointField
import SpontaneousStochasticity.Grad.AnnealedAdjoint

/-! # The mean flux when the mean defect tends to zero -/

public section

namespace SpontaneousStochasticity.Grad

open Homogenization MeasureTheory Filter
open scoped Topology InnerProductSpace

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- Vanishing mean defect identifies the mean flux with the effective
conductivity times the slope. -/
theorem shell_stationary_meanFlux_eq (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) (hν : 0 < ν) (e : Vec d) (F : ShellGradientL2 P)
    (hF : IsShellStationaryGradient P (fun ω => ν • (1 : Mat d) + κ ω 0) e F)
    (hlim : Tendsto (shellMeanDefect (shellSkewCoeffLaw P ν hκ)) atTop (𝓝 0)) :
    shellStationaryMeanFlux P ν κ e F =
      shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ) • HilbertVec.ofVec e := by
  let μ := shellSkewCoeffLaw P ν hκ
  let s := shellEffectiveConductivity μ
  have hs : 0 < s := (shell_effectiveConductivity_limit hP hκ ν hν).1
  let c := Real.sqrt s
  have hc : 0 < c := Real.sqrt_pos.2 hs
  let J := shellStationaryMeanFlux P ν κ e F
  let E := Real.sqrt (ν * (∫ ω, ‖HilbertVec.ofVec e + F ω‖ ^ 2 ∂P.toMeasure))
  apply HilbertVec.ext
  intro i
  let v : Vec d := Pi.single i 1
  have hv : vecNormSq v = 1 := by simp [vecNormSq, v, vecDot_single_left]
  let p := c⁻¹ • v
  let q := c • v
  have h (n : ℕ) :
      |⟪HilbertVec.ofVec p, J⟫_ℝ - vecDot q e| ≤
        E * Real.sqrt (2 * shellMeanDefect μ (n + 1 : ℕ)) := by
    let M : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
    have hh := shell_stationary_gradient_linear_bound hP hκ ν hν e F hF M p q
    have he := shell_meanDefect_eq_expectedResponse hP hκ ν hν ((n + 1 : ℕ) : ℤ) v hv
    exact hh.trans_eq (by rw [he]; rfl)
  have hcast : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℤ)) atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [eventually_ge_atTop m.toNat] with n hn
    omega
  have hi := (hlim.comp hcast).const_mul 2
  have hzero : Tendsto (fun n : ℕ => E * Real.sqrt (2 * shellMeanDefect μ ((n + 1 : ℕ) : ℤ)))
      atTop (𝓝 0) := by
    have hr : Tendsto (fun n : ℕ => 2 * shellMeanDefect μ ((n + 1 : ℕ) : ℤ)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply, μ] using hi
    have ht := (Real.continuous_sqrt.continuousAt.tendsto.comp hr).const_mul E
    simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using ht
  have hEq : ⟪HilbertVec.ofVec p, J⟫_ℝ = vecDot q e :=
    sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (ge_of_tendsto' hzero h) (abs_nonneg _)))
  have hi' : c⁻¹ * J i = c * e i := by
    rw [HilbertVec.inner_def, HilbertVec.toVec_ofVec] at hEq
    dsimp only [p, q] at hEq
    rw [vecDot_smul_left, vecDot_smul_left, vecDot_single_left, vecDot_single_left] at hEq
    exact hEq
  change J i = s * e i
  calc
    _ = c * (c⁻¹ * J i) := by rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    _ = _ := by
      rw [hi', ← mul_assoc, ← pow_two, Real.sq_sqrt hs.le]

/-- The two orientations of the coefficient have the same mean flux
when the mean defect of the original coefficient tends to zero. -/
theorem shell_stationary_meanFlux_adjoint_eq (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) (hν : 0 < ν) (e : Vec d) (F F' : ShellGradientL2 P)
    (hF : IsShellStationaryGradient P (fun ω => ν • (1 : Mat d) + κ ω 0) e F)
    (hF' : IsShellStationaryGradient P (fun ω => (ν • (1 : Mat d) + κ ω 0).transpose) e F')
    (hlim : Tendsto (shellMeanDefect (shellSkewCoeffLaw P ν hκ)) atTop (𝓝 0)) :
    shellStationaryMeanFlux P ν κ e F =
        shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ) • HilbertVec.ofVec e ∧
      shellStationaryMeanFlux P ν (fun ω x => -κ ω x) e F' =
        shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ) • HilbertVec.ofVec e := by
  have ht : (fun ω => (ν • (1 : Mat d) + κ ω 0).transpose) =
      fun ω => ν • (1 : Mat d) + -κ ω 0 := by
    funext ω
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hκ.2.2.1]
  refine ⟨shell_stationary_meanFlux_eq hP hκ ν hν e F hF hlim, ?_⟩
  have hneg := stationarySkewField_neg hκ
  have hl : Tendsto (shellMeanDefect (shellSkewCoeffLaw P ν hneg)) atTop (𝓝 0) := by
    rw [shellSkewCoeffLaw_neg_eq ν hκ]
    exact hlim
  have h := shell_stationary_meanFlux_eq hP hneg ν hν e F' (ht ▸ hF') hl
  rw [shellSkewCoeffLaw_neg_eq ν hκ] at h
  exact h

end SpontaneousStochasticity.Grad
