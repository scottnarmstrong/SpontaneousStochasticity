module

public import SpontaneousStochasticity.PairingScaling.Normalize
public import SpontaneousStochasticity.Blocks.RetainedSums
import SpontaneousStochasticity.Blocks.FieldSymmetry
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Pairing.Law
import SpontaneousStochasticity.Dirmean.HolderRepresentative
import SpontaneousStochasticity.Blocks.CutoffMoments
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction

/-! # Cutoff-scale pairing of local harmonic representatives -/

public section

namespace SpontaneousStochasticity.Dirmean

open Homogenization MeasureTheory Pairing PairingScaling
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

/-- Physical cubes with the same center are nested in increasing scales. -/
theorem dirichlet_openCube_mono {d : ℕ} (z : Vec d) {m n : ℤ} (h : m ≤ n) :
    openCube z ((3 : ℝ) ^ m) ⊆ openCube z ((3 : ℝ) ^ n) := by
  rw [Classical.openCube_eq_supBall z (zpow_pos (by norm_num : (0 : ℝ) < 3) m),
    Classical.openCube_eq_supBall z (zpow_pos (by norm_num : (0 : ℝ) < 3) n)]
  exact Metric.ball_subset_ball
    (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) h) (by norm_num))

/-- Apply the local pairing inequality to harmonic H¹ witnesses that
admit finite normalized Hölder norms on the pairing cube. -/
theorem dirichlet_abs_local_pairing_le {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (Creg : ℝ) (hβ₀ : 0 ≤ Creg * Real.sqrt γ) (hβ : Creg * Real.sqrt γ < 1 / 2)
    (ν : Set.Ioi (0 : ℝ)) (m : ℤ) (z : Vec d) (ω : OmegaReg d γ) :
    let U := openCube z ((3 : ℝ) ^ (m + 2))
    let V := openCube z ((3 : ℝ) ^ (m + 1))
    let Q := openCube z ((3 : ℝ) ^ m)
    let s := (effectiveDiffusivity P hP m ν : ℝ)
    let β := Creg * Real.sqrt γ
    let A := fun x => ν.1 • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅ ω.1 x
    ∀ (u v : H1Function U),
      IsDivFormWeakSolutionOn A U u 0 →
      IsDivFormWeakSolutionOn (fun x => (A x).transpose) U v 0 →
      ∀ (φ a b : Vec d → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Q →
      pairingTestSize m φ < ⊤ → a =ᵐ[volumeMeasureOn V] u.toFun → b =ᵐ[volumeMeasureOn V] v.toFun →
      holderPairNorm m β s V a 0 < ⊤ → holderPairNorm m β s V b 0 < ⊤ →
      ENNReal.ofReal |ν.1 * (volume Q).toReal⁻¹ *
        ∫ x in Q, φ x * vecDot (u.grad x) (v.grad x)| ≤
        pairingTestSize m φ * ENNReal.ofReal s * holderPairNorm m β s V a 0 *
          holderPairNorm m β s V b 0 * localPairingRandomScore hP Creg m ν z ω.1 := by
  intro U V Q s β A u v hu hv φ a b hs hc ht htest ha hb haN hbN
  have hV := Resolvent.killed_openCube_domain z ((3 : ℝ) ^ (m + 1))
  have hVU : V ⊆ U := dirichlet_openCube_mono z (by omega)
  let u' := u.restrict hV.isOpen hVU
  let v' := v.restrict hV.isOpen hVU
  have hβ' : β < 1 := hβ.trans (by norm_num)
  obtain ⟨p, hp, hpC, hpN⟩ := exists_dirichlet_continuous_representative hV.isOpen m hβ' u' ha haN
  obtain ⟨q, hq, hqC, hqN⟩ := exists_dirichlet_continuous_representative hV.isOpen m hβ' v' hb hbN
  have hγ : 0 < γ := by obtain ⟨h, _, _, _, _, _⟩ := hP; exact h.gamma_pos
  let κ := Algsuperdiff.Section3.Cutoff.cutoff m (Gauge.cutoffSampleOfOmegaReg hγ ω)
  have he (x : Vec d) : Blocks.retainedShellSum m ∅ ∅ ω.1 x = κ x :=
    Blocks.retainedShellSum_eq_abk_cutoff hγ ω m x
  have heA : A = fun x => ν.1 • (1 : Mat d) + κ x := by
    funext x
    exact congrArg (fun M => ν.1 • (1 : Mat d) + M) (he x)
  have heAt : (fun x => (A x).transpose) = fun x => ν.1 • (1 : Mat d) + -κ x := by
    funext x
    change (ν.1 • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅ ω.1 x).transpose = _
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
      Blocks.retainedShellSum_skew m ∅ ∅ ω.1 x, he]
  have hpw : IsDivFormWeakSolutionOn (fun x => ν.1 • (1 : Mat d) + κ x) V p 0 := by
    intro w
    have hh := isDivFormWeakSolutionOn_restrict hV.isOpen hVU (heA ▸ hu) w
    simpa only [hp] using hh
  have hqw : IsDivFormWeakSolutionOn (fun x => ν.1 • (1 : Mat d) + -κ x) V q 0 := by
    intro w
    have hh := isDivFormWeakSolutionOn_restrict hV.isOpen hVU (heAt ▸ hv) w
    simpa only [hq] using hh
  have hz : ContinuousOn (0 : Vec d → Vec d) (closure V) := by
    simpa only [Pi.zero_def] using continuousOn_const
  have hpair := abs_cutoff_pairing_le hP Creg hβ₀ hβ ν m z ω p q 0 0 φ hpC hqC hz hz hpw hqw
    hs hc ht (hpN ▸ haN) (hqN ▸ hbN)
  change |ν.1 * (volume Q).toReal⁻¹ * ∫ x in Q, φ x * vecDot (p.grad x) (q.grad x)| ≤
    (pairingTestSize m φ).toReal * s * (holderPairNorm m β s V p.toFun 0).toReal *
      (holderPairNorm m β s V q.toFun 0).toReal * (localPairingRandomScore hP Creg m ν z ω.1).toReal at hpair
  rw [hp, hq, hpN, hqN] at hpair
  have hs₀ : 0 ≤ s := (effectiveDiffusivity P hP m ν).2.le
  have hscore := localPairingRandomScore_lt_top hP Creg hβ₀ hβ m ν z ω.1
  have hh := ENNReal.ofReal_le_ofReal hpair
  rwa [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal htest.ne, ENNReal.ofReal_toReal haN.ne,
    ENNReal.ofReal_toReal hbN.ne, ENNReal.ofReal_toReal hscore.ne] at hh

end SpontaneousStochasticity.Dirmean
