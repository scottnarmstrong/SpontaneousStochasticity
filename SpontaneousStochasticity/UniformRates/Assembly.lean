module

public import SpontaneousStochasticity.UniformRates.Interfaces.Whitney
public import SpontaneousStochasticity.UniformRates.Interfaces.Closed
public import SpontaneousStochasticity.Interfaces.Bilinear
import SpontaneousStochasticity.Interfaces.Bilinear
import SpontaneousStochasticity.Interfaces.Contract
import SpontaneousStochasticity.Interfaces.Iterate
import SpontaneousStochasticity.BlockExpansion.Main
import SpontaneousStochasticity.Resolvent.Killed.MeasurableClass
import SpontaneousStochasticity.Resolvent.Killed.Resolvent
import SpontaneousStochasticity.Statements.Defs.TriadicCube
import SpontaneousStochasticity.Resolvent.Killed.SampleMeasurability
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Diffres.Viscosity
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import SpontaneousStochasticity.Pairing.Basic
import SpontaneousStochasticity.Newton.NewtonianField
import SpontaneousStochasticity.Resolvent.Killed.FluxTests
import SpontaneousStochasticity.Resolvent.Killed.Stream
import SpontaneousStochasticity.Resolvent.MaxPrinciple
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import SpontaneousStochasticity.Bilinear.LocalEnergy
import SpontaneousStochasticity.Holdercut.Finite
import SpontaneousStochasticity.Bilinear.LoadContinuity
import SpontaneousStochasticity.Perturb.HolderCalculus
import SpontaneousStochasticity.Interfaces.Common
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import SpontaneousStochasticity.ABKHomogenization.Homogenization
import Mathlib.MeasureTheory.Measure.Basic
import SpontaneousStochasticity.CutoffRegularity.LiteralDepth
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import SpontaneousStochasticity.PairingScaling.Normalize
import SpontaneousStochasticity.Bilinear.InteriorScales
import SpontaneousStochasticity.Holderlocal.ClosedRepresentative
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.PenalizedBoundaryComparison
import SpontaneousStochasticity.ABKHomogenization.UpperShells
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Algsuperdiff.Section5.Support.SkewTransfer
import SpontaneousStochasticity.Resolvent.Killed.Variational
import SpontaneousStochasticity.Perturb.SmoothLoad
import Algsuperdiff.Section4.Provider.ExcessDecay.AntisymmetricShift
import SpontaneousStochasticity.ABKHomogenization.UpperShellSize
import SpontaneousStochasticity.Bilinear.CutoffDatum
import Homogenization.CoarseGraining.Definitions
import SpontaneousStochasticity.Bilinear.UpperShellDivergence
import Mathlib.Analysis.Calculus.FDeriv.Mul
import SpontaneousStochasticity.Bilinear.UpperShellMoment
import SpontaneousStochasticity.Bilinear.DepthFactors
import SpontaneousStochasticity.Bilinear.PairFactorMoments
import SpontaneousStochasticity.Pairing.Law
import SpontaneousStochasticity.Gauge.Cutoff
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import SpontaneousStochasticity.Statements.Defs.OpenCube
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Homogenization.Deterministic.CoarseCaccioppoli.EnergyBridge.QuantitativeCutoff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import SpontaneousStochasticity.CutoffRegularity.Regularity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import SpontaneousStochasticity.Statements.Defs.ShellLaw
import Mathlib.MeasureTheory.Measure.Prod
import SpontaneousStochasticity.Bilinear.PowerIntegral
import SpontaneousStochasticity.Interfaces.Fixed
import SpontaneousStochasticity.Fixed.CutoffAdmission
import SpontaneousStochasticity.Fixed.DefectInterface
import SpontaneousStochasticity.Fixed.EllipticityMoment
import SpontaneousStochasticity.Defect.FieldGauges
import SpontaneousStochasticity.Defect.Transpose
import SpontaneousStochasticity.Iterate.BlockCount
import SpontaneousStochasticity.ABKHomogenization.ActiveScale
import SpontaneousStochasticity.Statements.Defs.EffectiveDiffusivity
import SpontaneousStochasticity.ABKHomogenization.Relative
import SpontaneousStochasticity.Iterate.Ratio
import Mathlib.Tactic.Linarith
import SpontaneousStochasticity.Pairing.RandomScore
import SpontaneousStochasticity.Defect.Class
import SpontaneousStochasticity.Pairing.HolderBounds
import SpontaneousStochasticity.Iterate.HalfOrder
import Homogenization.Book.Ch03.Definitions
import Homogenization.Besov.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Homogenization.Sobolev.Foundations.PoincareLpIntegral
import SpontaneousStochasticity.FractionalCaccioppoli.RateBase
import SpontaneousStochasticity.Blocks.CutoffMoments
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewAlgebra
import SpontaneousStochasticity.Pairing.ObjectiveBound
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import SpontaneousStochasticity.Iterate.SensitivityBase
import Mathlib.Analysis.Complex.ExponentialBounds
import SpontaneousStochasticity.UniformRates.FixedData
import SpontaneousStochasticity.UniformRates.Interfaces.Averages
import SpontaneousStochasticity.Closed.Transport

/-! # The common power in Proposition 2.5 and its fixed-data consequence -/

public section

namespace SpontaneousStochasticity.UniformRates

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Resolvent Set
open scoped ENNReal

/-- The constant chosen in Proposition 2.2 has the regularity property
used by the coupled contraction. -/
theorem regularityConstant_spec (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar) :
    Interfaces.Common.isCutoffPairingRegularityConstant d cstar
      (regularityConstant d cstar hc) := by
  let h := CutoffRegularity.cutoff_regularity d cstar hc
  exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose_spec⟩

private theorem remove_weight {b w g K : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1) (hw : b * g ≤ w)
    (v ρ : ℝ≥0∞) (h : v + ENNReal.ofReal w * ρ ≤ ENNReal.ofReal K) :
    v + ENNReal.ofReal g * ρ ≤ ENNReal.ofReal (b⁻¹ * K) := by
  have hi := (inv_pos.mpr hb).le
  have h₁ : 1 ≤ b⁻¹ := by rw [← one_div, one_le_div hb]; exact hb₁
  have h₂ : g ≤ b⁻¹ * w := by
    rw [inv_mul_eq_div, le_div_iff₀ hb, mul_comm]
    exact hw
  rw [ENNReal.ofReal_mul hi]
  refine le_trans ?_ (mul_le_mul_right h (ENNReal.ofReal b⁻¹))
  rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hi]
  refine add_le_add ?_ (mul_le_mul_left (ENNReal.ofReal_le_ofReal h₂) ρ)
  have he := ENNReal.ofReal_le_ofReal h₁
  rw [ENNReal.ofReal_one] at he
  simpa only [one_mul] using mul_le_mul_left he v

/-- Proposition 2.5 implies the fixed-data annealed rate at the very
same power, simultaneously for ordered viscosity pairs. -/
theorem rateII_of_rate (h : rateStmt) : Interfaces.Bilinear.rateIIStmt := by
  intro d cstar hd hc
  let : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  obtain ⟨κ, hk, _, _, γ₀, _, hγ₀, hcap, hr⟩ := h d cstar hd hc
  refine ⟨κ, hk, γ₀, hγ₀, hcap, ?_⟩
  intro γ hg hs M lam
  obtain ⟨K, hK, hb⟩ := (hr γ hg hs).2 M lam
  refine ⟨2 * K, by positivity, ?_⟩
  intro P hP
  obtain ⟨hp, hdif⟩ := hb lam le_rfl P hP
  exact signedBound_of_uniform _ P M lam κ K hK hp hdif

/-- Proposition 7.3. Intersect the pullbacks of the summability event over
the countable family of lattice cubes. The subsequent discount transfer
and operator limits are deterministic on this one event. -/
theorem closedCube (hunit : unitCauchyStmt) (htransport : transportStmt)
    (hcomplete : completionStmt) : closedCubeStmt := by
  intro d cstar hd hc
  let : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  intro κ hk
  obtain ⟨γ₀, hγ₀, hcap, hu⟩ := hunit d hd cstar hc κ hk
  refine ⟨γ₀, hγ₀, hcap, ?_⟩
  intro γ hg hs P hP
  obtain ⟨E, hm, hfull, hreg, he⟩ := hu γ hg hs P hP
  let z (M : ℤ) (n : Fin d → ℤ) : Vec d := fun i => (3 : ℝ) ^ (M - 2) * (n i : ℝ)
  let F (M : ℤ) (n : Fin d → ℤ) := Shell.dilate γ (M - 1) ∘ ShellField.translateSequence (z M n)
  have hF (M : ℤ) (n : Fin d → ℤ) : MeasurePreserving (F M n) P.toMeasure P.toMeasure :=
    Closed.closedCube_transport_measurePreserving hP (z M n) M
  let D := E ∩ ⋂ M, ⋂ n, F M n ⁻¹' E
  have hD : MeasurableSet D := hm.inter (MeasurableSet.iInter fun M =>
    MeasurableSet.iInter fun n => (hF M n).measurable hm)
  have hae : ∀ᵐ j ∂P.toMeasure, j ∈ E :=
    (ae_iff_measure_eq hm.nullMeasurableSet).mpr (hfull.trans measure_univ.symm)
  have hall : ∀ᵐ j ∂P.toMeasure, ∀ M n, F M n j ∈ E :=
    ae_all_iff.mpr fun M => ae_all_iff.mpr fun n => (hF M n).quasiMeasurePreserving.ae hae
  have hdFull : ∀ᵐ j ∂P.toMeasure, j ∈ D := by
    filter_upwards [hae, hall] with j hj hj'
    exact ⟨hj, mem_iInter.mpr fun M => mem_iInter.mpr fun n => hj' M n⟩
  refine ⟨D, hD, ((ae_iff_measure_eq hD.nullMeasurableSet).mp hdFull).trans measure_univ,
    inter_subset_left.trans hreg, ?_⟩
  intro j hj M n lam
  have hp : 0 < κ / (4 * (d : ℝ)) := div_pos hk.1 (by positivity)
  have hw := he (Gauge.dilateOmegaReg (M - 1) (Gauge.translateOmegaReg (z M n) j))
    (mem_iInter.mp (mem_iInter.mp hj.2 M) n)
  exact hcomplete d hd γ ⟨hg, hs.trans hcap⟩ j (z M n) _ (zpow_pos zero_lt_three M) lam _ hp
    (htransport d hd γ _ j M (z M n) _ hp hw lam)

end SpontaneousStochasticity.UniformRates
