module

public import SpontaneousStochasticity.Goodexit.GoodSites
import Algsuperdiff.Frozen.Section5.InjectionInLInftyV2
import Algsuperdiff.Section5.Support.SmallGammaRpow

/-!
# The shared constants for finite-cutoff good-cube estimates

The moment-based regularity constant is chosen first. With this choice the
injection estimate fixes the derivative threshold used in the very same
bad-path tests and in the analytic good-cube criterion.
-/

public section

namespace SpontaneousStochasticity.Goodexit

open Homogenization MeasureTheory Algsuperdiff.Section3 Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section5.Support
open scoped ENNReal

/-- The probability and analytic estimates admit the same good-cube event
with constants fixed before the model, viscosity, scale and load. -/
theorem exit_finiteCube_joint_constants (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ Creg Cinj gamma0 c Cfloor : ℝ,
      0 < Creg ∧ 0 < Cinj ∧ 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧ 0 < c ∧ 0 < Cfloor ∧
      ∀ M : ABKModel d, Disorder.cstar M = cstar → M.gamma ≤ gamma0 →
        (∀ (ep : ℝ), ep ∈ Set.Icc (Cfloor * Real.sqrt M.gamma *
            Real.rpow |Real.log M.gamma| (7 / 2)) (1 / 4) →
          ∀ (m : ℤ) (z : Vec d) (N : ℕ), 1 ≤ N →
            M.P.toMeasure
                {j | (N : ℕ∞) < translatedExitDepth M Creg (siteThresholdConst Cinj) ep m z j} ≤
              ENNReal.ofReal (2 * Real.exp (-(c * ep ^ (2 : ℕ) * M.gamma⁻¹ *
                |Real.log M.gamma| ^ (-6 : ℤ) * (3 : ℝ) ^ N)))) ∧
        ∀ ep : ℝ, ep ∈ Set.Ioc (0 : ℝ) (1 / 4) →
          ∀ (n : ℤ) (y : Vec d) (g : Vec d → Vec d)
            (ω : CutoffSample d), ω ∈ qEvent M Creg Cinj n y ep →
          ∀ (l : ℤ), n ≤ l → ∀ u v : H1Function (cubeSetAt y n),
            IsDirichletSolutionAt (coefficientCutoff M.nu l ω).toCoeffField y n u g →
            IsDirichletSolutionAt (fun _ => (Annealed.sigmaBar M n : ℝ) • (1 : Mat d)) y n v g →
            ENNReal.ofReal ((Annealed.sigmaBar M n : ℝ) * Real.rpow 3 (-(n : ℝ))) *
                eLpNorm (fun x => u.toFun x - v.toFun x) ⊤ (volume.restrict (cubeSetAt y n)) ≤
              ENNReal.ofReal (Cinj * ep * Real.rpow 3 ((n : ℝ) / 2)) *
                holderSeminormOn (cubeSetAt y n) (1 / 2) g ∧
            (⨅ uRep : Vec d → ℝ, ⨅ _ : IsCubeRepresentative y n u uRep,
                ENNReal.ofReal ((Annealed.sigmaBar M n : ℝ) * Real.rpow 3 (-(n : ℝ) / 2)) *
                  holderSeminormOn (cubeSetAt y n) (1 / 2) uRep) ≤
              ENNReal.ofReal (Cinj * Real.rpow 3 ((n : ℝ) / 2)) *
                holderSeminormOn (cubeSetAt y n) (1 / 2) g := by
  obtain ⟨Creg, hCreg, htail⟩ := translatedExitDepth_tail d cstar hcstar
  obtain ⟨ga, Cinj, hga, hCinj, hfinite⟩ :=
    Algsuperdiff.Frozen.Section5.injection_in_L_infty_v2 d cstar hcstar Creg hCreg
  obtain ⟨gp, c, Cfloor, hgp, hc, hCfloor, hprob⟩ := htail Cinj hCinj
  let gamma0 := min (1 / 32) (min ga gp)
  refine ⟨Creg, Cinj, gamma0, c, Cfloor, hCreg, hCinj, lt_min (by norm_num) (lt_min hga hgp),
    min_le_left _ _, hc, hCfloor, ?_⟩
  intro M hcs hsmall
  have ha := hsmall.trans ((min_le_right _ _).trans (min_le_left ga gp))
  have hp := hsmall.trans ((min_le_right _ _).trans (min_le_right ga gp))
  exact ⟨hprob M hcs hp, hfinite M hcs ha⟩

/-- A fixed positive accuracy lies above the percolation floor throughout
a smaller disorder window. -/
theorem exit_percolation_accuracy_window {Cfloor ep : ℝ} (hC : 0 ≤ Cfloor)
    (hep : ep ∈ Set.Ioc (0 : ℝ) (1 / 4)) :
    ∃ gamma0 : ℝ, 0 < gamma0 ∧ ∀ gamma : ℝ, 0 < gamma → gamma ≤ gamma0 →
      ep ∈ Set.Icc (Cfloor * Real.sqrt gamma * Real.rpow |Real.log gamma| (7 / 2)) (1 / 4) := by
  obtain ⟨g, hg, hsmall⟩ := exists_sqrt_mul_abs_log_rpow_le hC
    (by norm_num : (0 : ℝ) ≤ 7 / 2) hep.1
  exact ⟨g, hg, fun gamma hγ hγg =>
    ⟨by simpa only [mul_assoc] using hsmall gamma hγ hγg, hep.2⟩⟩

end SpontaneousStochasticity.Goodexit
