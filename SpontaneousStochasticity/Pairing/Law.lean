module

public import SpontaneousStochasticity.Pairing.UpperSemicontinuity
public import SpontaneousStochasticity.Statements.Defs.AnchoredStream
public import SpontaneousStochasticity.Pairing.Moments
public import SpontaneousStochasticity.Pairing.Stationarity
import SpontaneousStochasticity.CoarseObservables.CutoffAgreement

/-! # Local measurability and the fourth-moment law -/

public section

namespace SpontaneousStochasticity.Pairing

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Set
open scoped ENNReal Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- Local measurability uses exactly the shell evaluations of levels at most
the cutoff in the outer cube. -/
theorem measurable_localPairingRandomScore (hP : ShellLaw d gamma cstar P)
    (Creg : ℝ) (hβ₀ : 0 ≤ Creg * Real.sqrt gamma)
    (hβ : Creg * Real.sqrt gamma < 1 / 2) (r : ℤ)
    (ν : {v : ℝ // 0 < v}) (z : Vec d) :
    @Measurable (ShellSequence d) ℝ≥0∞ (Shell.lowerSigma r (openCube z ((3 : ℝ) ^ (r + 1)))) _
      (localPairingRandomScore hP Creg r ν z) :=
  measurable_localPairingRandomScore_of_coefficient hP Creg r ν z
    (measurable_localPairingScore r z hβ₀ hβ ν.2 (effectiveDiffusivity P hP r ν).2)

/-- The quadratic bound is finite for every continuous skew coefficient,
including all versions of the random local cutoff. -/
theorem localPairingRandomScore_lt_top (hP : ShellLaw d gamma cstar P)
    (Creg : ℝ) (hβ₀ : 0 ≤ Creg * Real.sqrt gamma)
    (hβ : Creg * Real.sqrt gamma < 1 / 2) (r : ℤ)
    (ν : {v : ℝ // 0 < v}) (z : Vec d) (j : ShellSequence d) :
    localPairingRandomScore hP Creg r ν z j < ⊤ := by
  let : CompactSpace (closure (openCube z ((3 : ℝ) ^ (r + 1)))) :=
    compactSpace_pairingCubeClosure z (r + 1)
  let k := pairingLocalCutoffField r z j
  obtain ⟨B, _, hB, _, _, _, hBk, _⟩ :=
    exists_pairing_coefficient_bounds ν (fun _ => k) k tendsto_const_nhds
  obtain ⟨C, _, h⟩ := exists_localPairing_score_bound (d := d) r hβ₀ hβ ν.2
    (effectiveDiffusivity P hP r ν).2
  exact (h z k B hB hBk).trans_lt ENNReal.ofReal_lt_top

/-- The paper's local pairing law. The fourth power of the real-valued
score is integrable, and its fourth-root moment is the same at every center. -/
theorem localPairing_law (hP : ShellLaw d gamma cstar P)
    (Creg : ℝ) (hβ₀ : 0 ≤ Creg * Real.sqrt gamma)
    (hβ : Creg * Real.sqrt gamma < 1 / 2) (r : ℤ)
    (ν : {v : ℝ // 0 < v}) (z : Vec d) :
    Measurable (localPairingScore r (Creg * Real.sqrt gamma) ν (effectiveDiffusivity P hP r ν) z) ∧
    @Measurable (ShellSequence d) ℝ≥0∞ (Shell.lowerSigma r (openCube z ((3 : ℝ) ^ (r + 1)))) _
      (localPairingRandomScore hP Creg r ν z) ∧
    (∀ j, localPairingRandomScore hP Creg r ν z j =
      localPairingRandomScore hP Creg r ν 0 (ShellField.translateSequence z j)) ∧
    Integrable (fun j => (localPairingRandomScore hP Creg r ν z j).toReal ^ (4 : ℕ)) P.toMeasure ∧
    (∫ j, (localPairingRandomScore hP Creg r ν z j).toReal ^ (4 : ℕ) ∂P.toMeasure) ^ (1 / 4 : ℝ) =
      (localPairingFourthMoment hP Creg r ν).toReal ∧
    localPairingFourthMoment hP Creg r ν < ⊤ := by
  let R := localPairingRandomScore hP Creg r ν z
  have hm := measurable_localPairingRandomScore hP Creg hβ₀ hβ r ν z
  have hma : Measurable R :=
    hm.mono (Shell.restrictionSigma_le_ambient (Iic r) _) le_rfl
  have hpow : AEMeasurable (fun j => R j ^ (4 : ℕ)) P.toMeasure := (hma.pow_const 4).aemeasurable
  have hI := integrable_toReal_of_lintegral_ne_top hpow
    (lintegral_localPairingRandomScore_pow_lt_top hP Creg hβ₀ hβ r ν z 4).ne
  refine ⟨measurable_localPairingScore r z hβ₀ hβ ν.2 (effectiveDiffusivity P hP r ν).2, hm,
    fun j => by simpa only [zero_add] using localPairingRandomScore_translate hP Creg r ν 0 z j,
    ?_, ?_, localPairingFourthMoment_lt_top hP Creg hβ₀ hβ r ν⟩
  · simpa only [ENNReal.toReal_pow] using hI
  · have hNonneg : ∀ᵐ j ∂P.toMeasure, 0 ≤ (R j).toReal ^ (4 : ℕ) :=
      Filter.Eventually.of_forall fun _ => by positivity
    have hPoint (j : ShellSequence d) : ENNReal.ofReal ((R j).toReal ^ (4 : ℕ)) = R j ^ (4 : ℕ) := by
      rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal
        (localPairingRandomScore_lt_top hP Creg hβ₀ hβ r ν z j).ne]
    rw [integral_eq_lintegral_of_nonneg_ae hNonneg (hma.ennreal_toReal.pow_const 4).aestronglyMeasurable]
    simp_rw [hPoint, ENNReal.toReal_rpow]
    exact congrArg ENNReal.toReal (localPairingRandomScore_fourthMoment_eq hP Creg r ν z)

/-- At cutoff zero the local coefficient uses the lower-shell part of the
anchored stream, with its prescribed positive-shell remainder. -/
theorem pairingLocalCutoff_zero_anchoredStream
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (z : Vec d) (j : OmegaReg d gamma)
    (x : closure (openCube z ((3 : ℝ) ^ ((0 : ℤ) + 1)))) :
    anchoredStream hgamma j x.1 =
      (pairingLocalCutoffField 0 z j.1).1 x +
        ∑' n : ℕ, (j.1 ((n : ℤ) + 1) x.1 - j.1 ((n : ℤ) + 1) 0) := by
  let := compactSpace_pairingCubeClosure z ((0 : ℤ) + 1)
  rw [pairingLocalCutoffField_val]
  exact CoarseObservables.anchoredStream_eq_localCutoff_zero_add _ hgamma j x

end SpontaneousStochasticity.Pairing
