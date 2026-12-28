module

public import SpontaneousStochasticity.Pairing.Basic
public import SpontaneousStochasticity.CoarseObservables.LocalCutoff
public import SpontaneousStochasticity.Statements.Defs.EffectiveDiffusivity
public import SpontaneousStochasticity.Gauge.Cutoff
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.CoarseObservables.CutoffAgreement
import SpontaneousStochasticity.CoarseObservables.LocalCutoffProperties

/-! # The everywhere-defined random pairing and its fourth moment -/

public section

namespace SpontaneousStochasticity.Pairing

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Homogenization MeasureTheory Set
open scoped ENNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

theorem compactSpace_pairingCubeClosure (z : Vec d) (r : ℤ) :
    CompactSpace (closure (openCube z ((3 : ℝ) ^ r))) := by
  apply isCompact_iff_compactSpace.mp
  rw [Classical.closure_openCube_eq_supClosedBall z (by positivity)]
  exact isCompact_closedBall _ _

/-- The locally observable cutoff, regarded as a continuous skew field. -/
noncomputable def pairingLocalCutoffField (r : ℤ) (z : Vec d) (j : ShellSequence d) :
    PairingSkewField (openCube z ((3 : ℝ) ^ (r + 1))) :=
  let U := openCube z ((3 : ℝ) ^ (r + 1))
  letI : CompactSpace (closure U) := compactSpace_pairingCubeClosure z (r + 1)
  ⟨CoarseObservables.localCutoff U r j, CoarseObservables.localCutoff_skew U r j⟩

/-- The underlying field is the existing local cutoff. -/
theorem pairingLocalCutoffField_val (r : ℤ) (z : Vec d) (j : ShellSequence d)
    [CompactSpace (closure (openCube z ((3 : ℝ) ^ (r + 1))))] :
    (pairingLocalCutoffField r z j).1 =
      CoarseObservables.localCutoff (openCube z ((3 : ℝ) ^ (r + 1))) r j := by
  unfold pairingLocalCutoffField
  rfl

/-- The local coefficient depends measurably on the restrictions of the lower shells. -/
theorem measurable_pairingLocalCutoffField (r : ℤ) (z : Vec d) :
    @Measurable (ShellSequence d) (PairingSkewField (openCube z ((3 : ℝ) ^ (r + 1))))
      (Shell.lowerSigma r (openCube z ((3 : ℝ) ^ (r + 1)))) _
      (pairingLocalCutoffField r z) := by
  let := compactSpace_pairingCubeClosure z (r + 1)
  have hz : z ∈ openCube z ((3 : ℝ) ^ (r + 1)) := by
    rw [Classical.openCube_eq_supBall z (by positivity)]
    exact Metric.mem_ball_self (by positivity)
  have hh := (CoarseObservables.measurable_localCutoff ⟨z, hz⟩ r).subtype_mk
    (p := fun k : C(closure (openCube z ((3 : ℝ) ^ (r + 1))), Mat d) =>
      ∀ x, matTranspose (k x) = -k x)
    (h := fun j => CoarseObservables.localCutoff_skew _ r j)
  convert hh using 1
  funext j
  exact Subtype.ext (pairingLocalCutoffField_val r z j)

/-- On the regularity event this version equals the genuine stationary cutoff. -/
theorem pairingLocalCutoffField_apply_omegaReg (hg : 0 < gamma) (r : ℤ) (z : Vec d)
    (j : OmegaReg d gamma) (x : closure (openCube z ((3 : ℝ) ^ (r + 1)))) :
    (pairingLocalCutoffField r z j.1).1 x = Cutoff.cutoff r (Gauge.cutoffSampleOfOmegaReg hg j) x.1 := by
  let := compactSpace_pairingCubeClosure z (r + 1)
  rw [pairingLocalCutoffField_val]
  exact CoarseObservables.localCutoff_eq_abk_cutoff _ r (Gauge.cutoffSampleOfOmegaReg hg j) x

/-- The score of §4 with the actual effective diffusivity and regularity exponent. -/
@[expose] noncomputable def localPairingRandomScore (hP : ShellLaw d gamma cstar P)
    (Creg : ℝ) (r : ℤ) (ν : {v : ℝ // 0 < v}) (z : Vec d) (j : ShellSequence d) : ℝ≥0∞ :=
  localPairingScore r (Creg * Real.sqrt gamma) ν (effectiveDiffusivity P hP r ν) z
    (pairingLocalCutoffField r z j)

/-- The coefficient and score may be read from the restrictions of the lower shells
whenever the deterministic score is Borel. -/
theorem measurable_localPairingRandomScore_of_coefficient
    (hP : ShellLaw d gamma cstar P) (Creg : ℝ) (r : ℤ)
    (ν : {v : ℝ // 0 < v}) (z : Vec d)
    (h : Measurable
      (localPairingScore r (Creg * Real.sqrt gamma) ν (effectiveDiffusivity P hP r ν) z)) :
    @Measurable (ShellSequence d) ℝ≥0∞ (Shell.lowerSigma r (openCube z ((3 : ℝ) ^ (r + 1)))) _
      (localPairingRandomScore hP Creg r ν z) :=
  h.comp (measurable_pairingLocalCutoffField r z)

/-- The fourth-root annealed moment, retaining its extended-real value until
the finiteness estimate is available. -/
@[expose] noncomputable def localPairingFourthMoment (hP : ShellLaw d gamma cstar P)
    (Creg : ℝ) (r : ℤ) (ν : {v : ℝ // 0 < v}) : ℝ≥0∞ :=
  (∫⁻ j, localPairingRandomScore hP Creg r ν 0 j ^ (4 : ℕ) ∂P.toMeasure) ^ (1 / 4 : ℝ)

end SpontaneousStochasticity.Pairing
