module

public import SpontaneousStochasticity.LocalBlock.FinePairNorm
public import SpontaneousStochasticity.Interfaces.Blocksetup
public import Homogenization.Geometry.ConvexDomain
public import SpontaneousStochasticity.Pairing.RandomScore
public import SpontaneousStochasticity.PairingScaling.Normalize
import SpontaneousStochasticity.Perturb.SmoothLoad
import Algsuperdiff.Assumptions.ShellField.J2Observable
import SpontaneousStochasticity.Resolvent.Killed.Variational

/-! # The pointwise pairing bound on a fine window -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open Interfaces.Blocksetup Pairing PairingScaling
open scoped ENNReal Matrix.Norms.Elementwise

private theorem localBlock_contDiff_increment {d : ℕ} (ω : ShellSequence d) (m n : ℤ) :
    ContDiff ℝ 2 (fun x => finiteShellIncrement ω m n x) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro l
  simp only [finiteShellIncrement_apply_entry]
  exact ContDiff.sum fun k _ => contDiff_pi.mp (contDiff_pi.mp ((ω k).contDiff_two) i) l

private theorem localBlock_loadContinuous {d : ℕ} {U : Set (Vec d)}
    {u : Vec d → ℝ} {F : Vec d → Vec d} (hu : ContinuousOn u (closure U))
    (hF : ContinuousOn F (closure U)) (H : CoeffField d) (hH : ContDiff ℝ 2 H) :
    ContinuousOn (fun x => F x + (u x - volumeAverage U u) • blockColumnDivergence H x)
      (closure U) := by
  apply hF.add
  apply (hu.sub continuousOn_const).smul
  apply Continuous.continuousOn
  apply continuous_pi
  intro j
  refine continuous_finsetSum _ (fun i _ => ?_)
  exact ((contDiff_pi.mp (contDiff_pi.mp hH i) j).continuous_fderiv (by norm_num)).clm_apply
    continuous_const

end SpontaneousStochasticity.LocalBlock
