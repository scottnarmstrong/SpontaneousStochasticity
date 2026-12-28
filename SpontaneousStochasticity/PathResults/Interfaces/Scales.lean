module

public import SpontaneousStochasticity.Goodexit.Admissible
public import SpontaneousStochasticity.Goodexit.SignedDepth
public import SpontaneousStochasticity.Goodexit.Scales
public import SpontaneousStochasticity.Threshold.Tails
public import SpontaneousStochasticity.CutoffRegularity.SignedGrid
public import Algsuperdiff.Process.Trajectory.ExitTimeChaining

/-! # Common signed depths for exits and regularity -/

public section

namespace SpontaneousStochasticity.PathResults

open Homogenization MarkovProcess MeasureTheory Set Goodexit CutoffRegularity Holdercut
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section5.Support
open Algsuperdiff.Process.ContinuousPath Algsuperdiff.StochasticProcess.Common.Regularity.Campanato
open SpontaneousStochasticity.Classical
open Algsuperdiff.Section4.Provider.Regularity Algsuperdiff.Section4.Support
open scoped ENNReal NNReal

noncomputable section

/-- The parameters determining the signed percolation depth and its exit threshold. -/
structure ExitParameters where
  reg : ℝ
  injection : ℝ
  tolerance : ℝ
  delta : Ioc (0 : ℝ) (1/4)

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- Proposition 3.10 uses the same translated depth for both signs. -/
@[expose] def exitDepth (hP : ShellLaw d γ cstar P) (p : ExitParameters)
    (ν : Ioi (0 : ℝ)) (m : ℤ) :=
  translatedExitDepth (CoarseObservables.cutoffABKModel P hP ν)
    p.reg p.injection p.tolerance m

/-- The threshold in Proposition 3.10, with value infinity at infinite depth. -/
@[expose] def threshold (hP : ShellLaw d γ cstar P) (p : ExitParameters)
    (ν : Ioi (0 : ℝ)) (m : ℤ) (z : Vec d) (j : ShellSequence d) :=
  Threshold.exitThreshold p.delta γ (exitDepth hP p ν m z j)

/-- Both probability estimates of Proposition 3.10 for a fixed choice of constants. -/
@[expose] def exitEstimates (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1/32)
    (hP : ShellLaw d γ cstar P) (p : ExitParameters) (c C : ℝ) : Prop :=
  letI : NeZero d := ⟨by omega⟩
  ∀ (ν : Ioi (0 : ℝ)) (m : ℤ),
    let Y := exitDepth hP p ν m
    (∀ z, Measurable (Y z)) ∧ (∀ z j, 1 ≤ Y z j) ∧
    (∀ z j, Y z j = Y 0 (ShellField.translateSequence z j)) ∧
    (∀ z (k : ℕ), 1 ≤ k → P.toMeasure {j | (k : ℕ∞) < Y z j} ≤
      ENNReal.ofReal (2 * Real.exp (-(C⁻¹ * γ⁻¹ * |Real.log γ| ^ (-6 : ℤ) * (3 : ℝ) ^ k)))) ∧
    ∀ (z : Vec d) (j : OmegaReg d γ) (y : ℕ), Y z j.1 = (y : ℕ∞) →
    ∀ (neg : Bool) (L : Vec d → PathLaw d) (K : SubMarkovKernelSemigroup (Vec d)),
      IsAdmissibleExitFamily hd hg j ν.2 neg L K →
      let τ := ContinuousPath.exitTime (openCube z ((3 : ℝ) ^ m))
      (∀ n : ℤ, n ≤ m - 3 → n ≤ m - (y : ℤ) →
        let T := lengthTimeScale ν cstar γ ((3 : ℝ) ^ n)
        ∀ x ∈ openCube z ((3 : ℝ) ^ (m-1)),
          (∫⁻ w, discountedStoppingWeight T⁻¹ τ w ∂(L x).toMeasure) ≤
            ENNReal.ofReal (Real.exp (-(c * (3 : ℝ) ^ (m-n))))) ∧
      ∀ t : ℝ≥0, 0 < t →
        let b := displacementMinScale ν cstar γ (t : ℝ) m
        threshold hP p ν m z j.1 ≤ ENNReal.ofReal b →
        ∀ x ∈ openCube z ((3 : ℝ) ^ (m-1)),
          (L x).toMeasure {w | τ w ≤ (t : ℝ≥0∞)} ≤ ENNReal.ofReal (Real.exp (-b / C))

/-- Proposition 3.10. A common depth controls both the Laplace transform at
every eligible scale and the exit probability at every eligible time. -/
@[expose] def cubeExitsStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ), 0 < cstar →
    ∃ (g : Ioc (0 : ℝ) (1/32)) (p : ExitParameters) (c C : ℝ), 0 < c ∧ 0 < C ∧
      ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ g.1) (P : ProbabilityMeasure (ShellSequence d))
        (hP : ShellLaw d γ cstar P),
        exitEstimates hd ⟨hγ.1, hγ.2.trans g.2.2⟩ hP p c C

/-- The depth in Proposition 3.11, with the infinite value retained if either
test has no finite separation. -/
@[expose] def signedDepth (hP : ShellLaw d γ cstar P) (ν : Ioi (0 : ℝ))
    (C α : ℝ) (k : ℕ) (m : ℤ) (y : Vec d) (j : ShellSequence d) : ℕ∞ := by
  classical
  exact if j ∈ literalCutoffDepthEvent hP ν C α m y then
    (literalCutoffDepth hP ν C α k m y j : ℕ∞) else ⊤

end

end SpontaneousStochasticity.PathResults
