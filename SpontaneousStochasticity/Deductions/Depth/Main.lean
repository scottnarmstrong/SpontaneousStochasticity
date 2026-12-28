module

public import SpontaneousStochasticity.Deductions.Boundary.Main
public import SpontaneousStochasticity.CutoffRegularity.EnergyTransfer
public import SpontaneousStochasticity.CutoffRegularity.SignedGrid
import SpontaneousStochasticity.CutoffRegularity.SignedEnergy
import SpontaneousStochasticity.CutoffRegularity.DepthProperties
import SpontaneousStochasticity.CutoffRegularity.Parameters

/-! # Regularity at every cutoff

Propositions 2.2 and 3.11. The integer in the definition of the scale separation
depends only on the dimension. The events of the finite cutoffs are intersected
before any data are chosen, and the infinite cutoff is treated on this event.
-/

public section

namespace SpontaneousStochasticity.Deductions.Depth

open SpontaneousStochasticity.CutoffRegularity
open Homogenization MeasureTheory Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.Regularity
open SpontaneousStochasticity.Classical SpontaneousStochasticity.Holdercut
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato
open scoped ENNReal

/-- Propositions 2.2 and 3.11. The integer added to the scale separation is chosen
before the constant in the nondegeneracy assumption. The Hölder estimate gives a
continuous representative on the selected region, and the same constants bound
the energy on every clipped cube. -/
theorem cutoffRegularity (d : ℕ) [NeZero d] :
    ∃ kC : ℕ, 11 ≤ kC ∧ ∀ cstar : ℝ, 0 < cstar →
    ∃ C1 Creg gamma0 : ℝ, 2 ≤ C1 ∧ 1 ≤ Creg ∧
      0 < gamma0 ∧ ∃ hgamma0 : gamma0 ≤ 1 / 32, Creg * Real.sqrt gamma0 ≤ 1 / 4 ∧
      ∀ {gamma : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
        (hP : ShellLaw d gamma cstar P) (hgamma : gamma ≤ gamma0)
        (m : ℤ) (y : Vec d) (nu : {v : ℝ // 0 < v}) (alpha : ℝ),
        0 < alpha → alpha ≤ 1 - Creg * Real.sqrt gamma →
          let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 :=
            ⟨(CoarseObservables.cutoffABKModel P hP nu).shellPrefix.gamma_pos,
              hgamma.trans hgamma0⟩
          let X := literalCutoffDepth hP nu C1 alpha kC m
          let E := literalCutoffDepthEvent hP nu C1 alpha m y
          let Q := openCube y (3 ^ m)
          let Q' := openCube y (3 ^ (m - 1))
          let s := (effectiveDiffusivity P hP m nu : ℝ)
          MeasurableSet E ∧ P.toMeasure E = 1 ∧ Measurable (X y) ∧
            (∀ v j, X (y + v) j = X y (ShellField.translateSequence v j)) ∧
            (∀ N : ℕ, P.toMeasure {j | N ≤ X y j} ≤
              ENNReal.ofReal (Creg * Real.exp
                (-((1 - alpha) ^ 2 * ((N : ℝ) - Creg)) / (Creg * gamma)))) ∧
            ∀ᵐ j ∂P.toMeasure, j ∈ E ∧ ∃ hj : j ∈ OmegaReg d gamma,
              ∀ sign : Bool, ∀ L : Option ℤ, (∀ l ∈ L, m ≤ l) →
                let b := fun (l : ℤ) x => (if sign then (1 : ℝ) else -1) •
                  Cutoff.cutoff l (Gauge.cutoffSampleOfOmegaReg hg.1 ⟨j, hj⟩) x
                let bInf := fun x => (if sign then (1 : ℝ) else -1) • anchoredStream hg ⟨j, hj⟩ x
                ∀ (g : Vec d → Vec d), holdercutDataSeminorm Q g < ∞ →
                  ∀ u : H1Function Q,
                    IsDivFormWeakSolutionOn (fun x => (nu : ℝ) • (1 : Mat d) + (L.elim bInf b) x)
                      Q u g →
                    ∀ V : Set (Vec d), (V = Q' ∨ (V = closure Q ∧
                      ∃ w : H10Function Q, u = w.toH1Function)) →
                      (∃ v : Vec d → ℝ, v =ᵐ[volume.restrict (V ∩ Q)] u.toFun ∧
                        ContinuousOn v V ∧
                        (V = closure Q → ∀ x ∈ closure Q \ Q, v x = 0) ∧
                        ∀ x ∈ V, ∀ z ∈ V,
                          (3 : ℝ) ^ (alpha * (m : ℝ)) * |v x - v z| ≤
                            Creg * (3 : ℝ) ^ ((1 - alpha) * (X y j : ℝ) / 2) *
                              holdercutEstimateDatum m y s u.toFun g * euclideanDist x z ^ alpha) ∧
                      ∀ x ∈ V ∩ Q, ∀ n : ℤ, n ≤ m - (X y j : ℤ) →
                        let f := fun w => Real.sqrt (vecNormSq (u.grad w))
                        Real.sqrt nu * normalizedL2On (truncatedOpenCube y x (3 ^ m) (3 ^ n)) f ≤
                          Creg * (3 : ℝ) ^ ((1 - alpha) * ((m : ℝ) - n)) *
                            (Real.sqrt nu * normalizedL2On Q f +
                              (Real.sqrt s)⁻¹ * (3 : ℝ) ^ ((m : ℝ) / 2) *
                                (holdercutDataSeminorm Q g).toReal) :=
  Deductions.Boundary.cutoffRegularity d

end SpontaneousStochasticity.Deductions.Depth
