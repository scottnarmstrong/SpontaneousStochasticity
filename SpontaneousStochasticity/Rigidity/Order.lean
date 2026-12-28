module

public import SpontaneousStochasticity.Statements.Defs.CurrentEnergy
public import SpontaneousStochasticity.Statements.Defs.TriadicCube
public import SpontaneousStochasticity.Statements.Defs.ShellLaw
public import SpontaneousStochasticity.Gauge.Cutoff
import SpontaneousStochasticity.Cellprob.CellEvent
import SpontaneousStochasticity.Cellprob.Factors
import Homogenization.Ambient.HilbertFinite
import Homogenization.Book.Ch02.MultiscaleEllipticity
import Homogenization.Ambient.CoefficientFieldHilbert
import Homogenization.CoarseGraining.SharpBlockBounds.DiagonalSandwich
import SpontaneousStochasticity.Cellpair.Cost
import SpontaneousStochasticity.Cellpair.DoubledDensity
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import SpontaneousStochasticity.Cellpair.CoarseComparison
import SpontaneousStochasticity.Viscous.Data.Series
import SpontaneousStochasticity.Cellpair.H1Projection
import SpontaneousStochasticity.Cellpair.ProjectionPairing
import SpontaneousStochasticity.Statements.Defs.CurrentEnergy
import SpontaneousStochasticity.Gauge.Cutoff
import SpontaneousStochasticity.Cellpair.CellInequality
import SpontaneousStochasticity.Cellpair.Projection
import SpontaneousStochasticity.Cellpair.CurrentRestriction
import SpontaneousStochasticity.Cellpair.FiniteMinkowski
import Homogenization.Besov.Poincare.Projection
import Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence.LocalizationBasicSplit
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import SpontaneousStochasticity.Cellpair.GeometricSum
import Mathlib.Analysis.SpecificLimits.Normed
import SpontaneousStochasticity.Cellpair.OpenTelescope
import SpontaneousStochasticity.Cellpair.TrialEnergy
import SpontaneousStochasticity.Gauge.Covariance
import Homogenization.Sobolev.Foundations.DifferenceQuotient
import SpontaneousStochasticity.Statements.Defs.TriadicCube
import SpontaneousStochasticity.Statements.Defs.DirichletTrial
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import SpontaneousStochasticity.Rigidity.Energy
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The bounded-depth subsequence and the order of the gradient test limits -/

public section

namespace SpontaneousStochasticity.Rigidity

open Homogenization MeasureTheory Filter Cellprob
open scoped ENNReal Topology

private theorem gradient_test_limit
    {p e r : ℕ → ℝ} {a b C : ℝ} (he : Tendsto e atTop (𝓝 0))
    (hr : Tendsto r atTop (𝓝 0))
    (hbound : ∀ n l, |p n| ≤
      (C * (r l) ^ (-1 / 4 : ℝ) * e n + C * (r l) ^ (1 / 2 : ℝ)) * (a + r l * b)) :
    Tendsto p atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hrs : Tendsto (fun l => (r l) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp hr
    rw [Real.sqrt_zero] at h
    simpa only [Function.comp_def, Real.sqrt_eq_rpow] using h
  have ht : Tendsto (fun l => (C * (r l) ^ (1 / 2 : ℝ)) * (a + r l * b)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      (tendsto_const_nhds.mul hrs).mul
        (tendsto_const_nhds.add (hr.mul (tendsto_const_nhds (x := b))))
  obtain ⟨l, hl⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  have hfixed : Tendsto
      (fun n => (C * (r l) ^ (-1 / 4 : ℝ) * e n + C * (r l) ^ (1 / 2 : ℝ)) *
        (a + r l * b)) atTop (𝓝 ((C * (r l) ^ (1 / 2 : ℝ)) * (a + r l * b))) := by
    simpa only [mul_zero, zero_add] using
      ((tendsto_const_nhds.mul he).add tendsto_const_nhds).mul tendsto_const_nhds
  apply eventually_atTop.mp
  filter_upwards [hfixed.eventually (gt_mem_nhds hl)] with n hn
  simpa only [Real.dist_eq, sub_zero] using (hbound n l).trans_lt hn

/-- Positive viscosities at most one, the index set of the rigidity family. -/
abbrev RigidityViscosity := {nu : ℝ // 0 < nu ∧ nu ≤ 1}

private theorem dyadic_limit {u : ℕ → ℕ} (hu : StrictMono u) :
    Tendsto (fun n => (2 : ℝ) ^ (-(u n : ℤ))) atTop (𝓝 0) := by
  simp only [zpow_neg, zpow_natCast, ← inv_pow]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (by norm_num)).comp hu.tendsto_atTop

end SpontaneousStochasticity.Rigidity
