module

public import SpontaneousStochasticity.Deductions.Flux.Energy
public import SpontaneousStochasticity.Grad.MeanDefect
public import SpontaneousStochasticity.Grad.StationaryFluxResponse
public import SpontaneousStochasticity.Blocks.ClassMembership
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! # Identification of the mean flux from the mean defect -/

@[expose] public section

namespace SpontaneousStochasticity.Deductions.Flux

open Homogenization MeasureTheory Grad Filter
open scoped InnerProductSpace Topology

/-- Lemma 4.2 identifies the mean defect with the expected linear response
for reciprocal square root loadings in every unit direction. -/
def meanDefectResponseStmt : Prop :=
  ∀ {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (_hP : ShellLaw d γ cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) (_hν : 0 < ν) (n : ℤ) (e : Vec d) (_he : vecNormSq e = 1),
    let μ := shellSkewCoeffLaw P ν hκ
    shellMeanDefect μ n = shellExpectedResponseAt μ n (shellEffectiveConductivity μ) e

/-- Lemma 4.2 supplies the effective scalar and decay of the mean defect,
for both orientations of the retained cutoff. -/
def cutoffDefectLimitStmt : Prop :=
  ∀ {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (m : ℤ) (ν : {v : ℝ // 0 < v}),
    let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
    let μ := shellSkewCoeffLaw P ν.1 hκ
    let μt := shellSkewCoeffLaw P ν.1 (stationarySkewField_neg hκ)
    (shellEffectiveConductivity μ = (effectiveDiffusivity P hP m ν : ℝ) ∧
      Tendsto (shellMeanDefect μ) atTop (𝓝 0)) ∧
    (shellEffectiveConductivity μt = (effectiveDiffusivity P hP m ν : ℝ) ∧
      Tendsto (shellMeanDefect μt) atTop (𝓝 0))

variable {d : ℕ} {γ cstar ρ : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {κ : ShellSequence d → Vec d → Mat d}

/-- With reciprocal loadings on each coordinate axis, the expected response
bounds the discrepancy in that coordinate. The mean defect tends to zero. -/
theorem meanFlux (hresponse : meanDefectResponseStmt) (hP : ShellLaw d γ cstar P)
    (hκ : Blocks.IsStationarySkewField P κ ρ) (ν : ℝ) (hν : 0 < ν) (e : Vec d)
    (F : ShellGradientL2 P)
    (hF : IsShellStationaryGradient P (fun ω => ν • (1 : Mat d) + κ ω 0) e F)
    (hs : 0 < shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ))
    (hlim : Tendsto (shellMeanDefect (shellSkewCoeffLaw P ν hκ)) atTop (𝓝 0)) :
    shellStationaryMeanFlux P ν κ e F =
      shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ) • HilbertVec.ofVec e := by
  let μ := shellSkewCoeffLaw P ν hκ
  let s := shellEffectiveConductivity μ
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
    have he := hresponse hP hκ ν hν ((n + 1 : ℕ) : ℤ) v hv
    exact hh.trans_eq (by rw [he]; rfl)
  have hcast : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℤ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℤ)).comp (tendsto_add_atTop_nat 1)
  have hzero : Tendsto (fun n : ℕ => E * Real.sqrt (2 * shellMeanDefect μ ((n + 1 : ℕ) : ℤ)))
      atTop (𝓝 0) := by
    have hr : Tendsto (fun n : ℕ => 2 * shellMeanDefect μ ((n + 1 : ℕ) : ℤ)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply, μ] using (hlim.comp hcast).const_mul 2
    have ht := (Real.continuous_sqrt.continuousAt.tendsto.comp hr).const_mul E
    simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using ht
  have hEq : ⟪HilbertVec.ofVec p, J⟫_ℝ = vecDot q e :=
    sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (ge_of_tendsto' hzero h) (abs_nonneg _)))
  have hi : c⁻¹ * J i = c * e i := by
    rw [HilbertVec.inner_def, HilbertVec.toVec_ofVec] at hEq
    dsimp only [p, q] at hEq
    rwa [vecDot_smul_left, vecDot_smul_left, vecDot_single_left, vecDot_single_left] at hEq
  change J i = s * e i
  calc
    _ = c * (c⁻¹ * J i) := by rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    _ = _ := by rw [hi, ← mul_assoc, ← pow_two, Real.sq_sqrt hs.le]

end SpontaneousStochasticity.Deductions.Flux
