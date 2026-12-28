module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Local
public import SpontaneousStochasticity.Blocksetup.Gauges
import SpontaneousStochasticity.BlockExpansion.BelowCutoff.Primitive
import SpontaneousStochasticity.BlockExpansion.BelowCutoff.Depth
import SpontaneousStochasticity.BlockExpansion.BelowCutoff.TopEnergy
import SpontaneousStochasticity.Blocksetup.BlockHarmonic
import all SpontaneousStochasticity.Blocksetup.BlockHolder
import all SpontaneousStochasticity.Blocksetup.CutoffEllipticity
import all SpontaneousStochasticity.Blocksetup.HolderMomentBounds
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Finite.Properties

/-! # Cutoff-scale oscillation via inverse coarse ellipticity -/

public section

namespace SpontaneousStochasticity.BlockExpansion.BelowCutoff

open Homogenization MeasureTheory Filter Interfaces.Common
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open scoped ENNReal

variable {d : ℕ} {γ cstar R : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open Blocksetup Book.Ch02

/-- The factor in the coarse Poincaré inequality in coordinates centered at z. -/
noncomputable abbrev inverseFactor (ν : Set.Ioi (0 : ℝ)) (r : ℤ)
    (s : ℝ) (adj : Bool) (z : Vec d) (ω : ShellSequence d) : ℝ :=
  blockInverseEllipticity r s (centeredFamily ν r z adj ω)

private theorem inverse_nonneg [NeZero d] (ν : Set.Ioi (0 : ℝ)) (r : ℤ)
    (s : Set.Ioi (0 : ℝ)) (adj : Bool) (z : Vec d) (ω : ShellSequence d) :
    0 ≤ inverseFactor ν r s adj z ω :=
  mul_nonneg s.2.le (inv_nonneg.mpr (lambdaSq_nonneg _ _ (by norm_num)
    (by norm_num [MultiscaleExponent.IsAdmissible])))

/-- Lemma 4.7 at depth zero controls the square root of the inverse
ellipticity at order 128, after changing the summability index. -/
theorem inverse_moment (hf : cutoffFieldsStmt) (hc : 0 < cstar)
    (hd : 2 ≤ d) [NeZero d] :
    ∃ B g : ℝ, 0 < B ∧ 0 < g ∧ ∀ {γ : ℝ}, 0 < γ → γ ≤ g →
    ∀ {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
      (ν : Set.Ioi (0 : ℝ)) (r : ℤ) (adj : Bool) (z : Vec d),
    Moment P 128 B (fun ω => Real.sqrt (inverseFactor ν r (effectiveDiffusivity P hP r ν) adj z ω)) := by
  obtain ⟨C, g, hC, hg, _, H⟩ := hf d cstar hc hd
  let L := ((25 : ℝ) * Real.exp 4) * Real.rpow (1 / 4) (2 / 2 - 2 / 1)
  have hL : 0 < L := mul_pos (by positivity) (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨Real.sqrt (L * (C * 64^4)), g, by positivity, hg, ?_⟩
  intro γ hγ hsmall P hP ν r adj z
  let s := effectiveDiffusivity P hP r ν
  let X := inverseFactor ν r s adj z
  have hn : ∀ ω, 0 ≤ X ω := inverse_nonneg ν r s adj z
  have hX : Moment P 64 (L * (C * 64^4)) X := by
    have hm : Measurable X := block_inverse_ellipticity_measurable ν z r r ∅ ∅ s adj
    have hZ : Moment P 64 (C * 64^4) (fun ω =>
        CoarseObservables.relativeCoarseEllipticity (originCube d r) (centeredFamily ν r z adj ω)
          (1/32) s) := by
      simpa only [mul_zero, pow_zero, mul_one, Nat.cast_zero, add_zero] using
        ((H γ hγ hsmall P hP r ν z 64 (by norm_num) adj).2.2 0).1
    refine (eLpNorm_mono_ae_real hm.aestronglyMeasurable ?_).trans (moment_scale hL.le hZ)
    filter_upwards with ω
    rw [Real.norm_of_nonneg (hn ω)]
    exact blocksetup_cutoff_inverse_le_relative _ _ s
  have hh := blocksetup_moment_rpow (p := 128) (k := 1/2) (μ := P.toMeasure)
    (B := L * (C * 64^4)) (by norm_num) (by positivity) hn
    (by rw [show (128 : ℝ) * (1/2) = 64 by norm_num]; exact hX)
  simp only [← Real.sqrt_eq_rpow] at hh
  exact hh

/-- The coarse Poincaré estimate on the cube at the cutoff, with the
gradient in the stationary realization and the specified orientation. -/
theorem oscillation (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)},
    ShellLaw d γ cstar P → ∀ (ν : Set.Ioi (0 : ℝ)) (r : ℤ) (s : Set.Ioi (0 : ℝ))
      (adj : Bool) (z : Vec d) (ω : ShellSequence d) (u : H1Function (cube z r))
      (f : Vec d → Vec d), u.grad =ᵐ[volume.restrict (cube z r)] f →
      IsDivFormWeakSolutionOn (coeff ν r adj ω) (cube z r) u 0 →
      (3 : ℝ) ^ (-r) * Classical.normalizedCubeOscillation (cube z r) u.toFun ≤
        C * Real.sqrt (inverseFactor ν r s adj z ω) * blockNormalizedEnergy ν s (cube z r) f := by
  obtain ⟨C, hC, H⟩ := exists_blocksetup_coarse_oscillation d
  refine ⟨C, hC, ?_⟩
  intro γ cstar P hP ν r s adj z ω u f he hu
  have hk := signed_stationary hP r adj
  let k : C(Vec d, Mat d) := ⟨signedSkew r adj ω, hk.2.1 ω⟩
  have H' := H r z ν s k (hk.2.2.1 ω) u hu
  have hor := blocksetup_orient_inverse ν s z r (Blocks.retainedShellSum r ∅ ∅ ω)
    k (Blocks.retainedShellSum_skew r ∅ ∅ ω) (hk.2.2.1 ω) adj (fun _ => rfl)
  rw [hor, energy_congr _ _ he] at H'
  exact H'

end SpontaneousStochasticity.BlockExpansion.BelowCutoff
