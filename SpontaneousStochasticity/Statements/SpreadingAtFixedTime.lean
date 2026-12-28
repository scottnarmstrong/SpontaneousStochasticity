module

import SpontaneousStochasticity.Proofs.SpreadingAtFixedTime
public import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
public import SpontaneousStochasticity.Statements.Defs.ShellLaw
public import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
public import SpontaneousStochasticity.Statements.Defs.RescaledTimeLaw
public import SpontaneousStochasticity.Statements.Defs.RescaledDifferenceLaw
public import SpontaneousStochasticity.Statements.Defs.GaussianFitDistance

/-! # Spreading at a fixed time -/

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Algsuperdiff.Frozen.Assumptions Homogenization MarkovProcess MeasureTheory
open scoped ENNReal NNReal

/-- Gaussian approximation, small-ball and two-particle separation estimates, and
matching annealed bounds, up to a logarithm, on the distance to the Gaussian laws
(Theorem 1.2). -/
theorem spreadingAtFixedTime (d : ℕ) (_hd : 2 ≤ d) :
    ∃ c0 Cd : ℝ, 0 < c0 ∧ 0 < Cd ∧
      ∀ (cstar : ℝ) (hcstar : 0 < cstar),
        ∃ (gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32}) (c C : ℝ), 0 < c ∧ 0 < C ∧
          ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
            (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
            let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 :=
              ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
            ∀ (viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d),
              (∀ j nu, IsViscousPathFamily hg j nu (viscous j nu)) →
              ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
                (L : A → Vec d → PathLaw d), IsInviscidLimitFamily P viscous A hAreg L →
                ∀ (t : ℝ≥0) (ht : 0 < t),
                  let timeLaw := fun j : A => rescaledTimeLaw hg hcstar t ht (L j 0)
                  let normal2 := gaussianLaw (0 : Vec d) (Matrix.diagonal (fun _ => 2))
                    (Matrix.PosSemidef.diagonal (fun _ => by norm_num))
                  let normal4 := gaussianLaw (0 : Vec d) (Matrix.diagonal (fun _ => 4))
                    (Matrix.PosSemidef.diagonal (fun _ => by norm_num))
                  (∃ G : Set (ShellSequence d), ∃ hGA : G ⊆ A,
                    MeasurableSet G ∧
                    ENNReal.ofReal
                      (1 - Real.exp (-(Real.rpow gamma (-(1 : ℝ) / 2) *
                        Real.rpow (1 + |Real.log gamma|) (-8)))) ≤ P.toMeasure G ∧
                    ∀ j, ∀ hj : j ∈ G,
                      let sample : A := ⟨j, hGA hj⟩
                      let law := timeLaw sample
                      let paths := L sample 0
                      boundedLipschitzDist law normal2 ≤ C * Real.rpow gamma (1 / 4) ∧
                      (∀ r : ℝ, 0 < r → ∀ y : Vec d,
                        law.toMeasure {z | euclideanDist z y ≤ r} ≤ ENNReal.ofReal
                          (Cd * r ^ d + C *
                            Real.rpow gamma ((d : ℝ) / (4 * ((d : ℝ) + 1))))) ∧
                      boundedLipschitzDist (rescaledDifferenceLaw hg hcstar t ht paths) normal4
                        ≤ 2 * C * Real.rpow gamma (1 / 4) ∧
                      (3 / 4 : ℝ≥0∞) ≤ (paths.toMeasure.prod paths.toMeasure)
                        {w : ContinuousPath (Vec d) × ContinuousPath (Vec d) |
                          c0 * inviscidSpreadingLength hg hcstar t <
                            euclideanNorm (w.1 t - w.2 t)}) ∧
                  Measurable (fun j : A => gaussianFitDistance (timeLaw j)) ∧
                  c * Real.sqrt gamma ≤
                    ∫ j : A, gaussianFitDistance (timeLaw j)
                      ∂(P.toMeasure.comap ((↑) : A → ShellSequence d)) ∧
                  ∫ j : A, gaussianFitDistance (timeLaw j)
                      ∂(P.toMeasure.comap ((↑) : A → ShellSequence d)) ≤
                    C * Real.sqrt gamma * Real.rpow (1 + |Real.log gamma|) (9 / 2) :=
  by exact SpontaneousStochasticity.Proofs.spreadingAtFixedTime d _hd

end SpontaneousStochasticity
