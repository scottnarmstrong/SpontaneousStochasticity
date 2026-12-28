module

public import SpontaneousStochasticity.CutoffRegularity.DepthTail
public import SpontaneousStochasticity.CutoffRegularity.LiteralTests
import SpontaneousStochasticity.Shell.Actions

/-! # The common signed depth with the literal defects -/

public section

namespace SpontaneousStochasticity.CutoffRegularity

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Provider.Regularity Homogenization MeasureTheory

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The one-sign depth with the two source tests and an infinite extension
outside the regularity carrier. -/
@[expose] noncomputable def literalOneSignDepth (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (C1 alpha : ℝ) (m : ℤ) (j : ShellSequence d) : ℕ∞ := by
  classical
  exact if hj : j ∈ OmegaReg d gamma then
    literalSeparationDepth (CoarseObservables.cutoffABKModel P hP nu) (stepOneDelta C1 alpha) m
      (Gauge.cutoffSampleOfOmegaReg (CoarseObservables.cutoffABKModel P hP nu).shellPrefix.gamma_pos
        ⟨j, hj⟩)
    else ⊤

/-- The event in §3.5 using finite literal depths for both signs. -/
@[expose] def literalCutoffDepthEvent (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (C1 alpha : ℝ) (m : ℤ) (y : Vec d) : Set (ShellSequence d) :=
  {j | let j' := ShellField.translateSequence y j
       literalOneSignDepth hP nu C1 alpha m j' < ⊤ ∧
         literalOneSignDepth hP nu C1 alpha m (ShellField.negateSequence j') < ⊤}

/-- The common cutoff depth, with the pointwise tests and the
prescribed fallback on the complement of the finite-depth event. -/
@[expose] noncomputable def literalCutoffDepth (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (C1 alpha : ℝ) (kC : ℕ) (m : ℤ)
    (y : Vec d) (j : ShellSequence d) : ℕ := by
  classical
  let j' := ShellField.translateSequence y j
  let a := literalOneSignDepth hP nu C1 alpha m j'
  let b := literalOneSignDepth hP nu C1 alpha m (ShellField.negateSequence j')
  exact if a < ⊤ ∧ b < ⊤ then max a.toNat b.toNat + kC + 3 else kC + 3

private theorem literalOneSignDepth_ae_eq (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (C1 alpha : ℝ) (m : ℤ) :
    literalOneSignDepth hP nu C1 alpha m =ᵐ[P.toMeasure] oneSignDepth hP nu C1 alpha m := by
  let M := CoarseObservables.cutoffABKModel P hP nu
  rw [show P.toMeasure = Measure.map (Subtype.val : Cutoff.CutoffSample d → ShellSequence d)
    (Cutoff.cutoffSampleLaw M).toMeasure from (Cutoff.map_cutoffSampleLaw_val M).symm]
  apply (MeasurableEmbedding.subtype_coe (Cutoff.measurableSet_lowerTailGoodSet d)).ae_map_iff.mpr
  filter_upwards [literalSeparationDepth_ae_eq M (stepOneDelta C1 alpha) m] with j hj
  classical
  by_cases h : j.1 ∈ OmegaReg d gamma
  · have he : Gauge.cutoffSampleOfOmegaReg M.shellPrefix.gamma_pos ⟨j.1, h⟩ = j :=
      Subtype.ext rfl
    simp only [literalOneSignDepth, oneSignDepth, dite_eq_left h, he]
    exact hj
  · simp only [literalOneSignDepth, oneSignDepth, dite_eq_right h]

/-- At fixed parameters, translation and sign symmetry carry the
almost-everywhere agreement simultaneously to both signed samples. -/
private theorem ae_signed_literalOneSignDepth_eq (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (C1 alpha : ℝ) (m : ℤ) (y : Vec d) :
    ∀ᵐ j ∂P.toMeasure,
      let a := ShellField.translateSequence y j
      let b := ShellField.negateSequence a
      literalOneSignDepth hP nu C1 alpha m a = oneSignDepth hP nu C1 alpha m a ∧
        literalOneSignDepth hP nu C1 alpha m b = oneSignDepth hP nu C1 alpha m b := by
  have ht := Shell.measurePreserving_translate hP y
  have hneg := (Shell.measurePreserving_negate hP).comp ht
  have he := literalOneSignDepth_ae_eq hP nu C1 alpha m
  filter_upwards [ht.quasiMeasurePreserving.tendsto_ae.eventually he,
    hneg.quasiMeasurePreserving.tendsto_ae.eventually he] with j hj hj'
  exact ⟨hj, hj'⟩

/-- The literal and representative depths agree almost surely, including
the branches where the prescribed fallback is used. -/
theorem literalCutoffDepth_ae_eq (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (C1 alpha : ℝ) (kC : ℕ) (m : ℤ) (y : Vec d) :
    literalCutoffDepth hP nu C1 alpha kC m y =ᵐ[P.toMeasure]
      cutoffDepth hP nu C1 alpha kC m y := by
  filter_upwards [ae_signed_literalOneSignDepth_eq hP nu C1 alpha m y] with j hj
  classical
  let F (a b : ℕ∞) :=
    if a < ⊤ ∧ b < ⊤ then max a.toNat b.toNat + kC + 3 else kC + 3
  exact congrArg₂ F hj.1 hj.2

/-- The two finite-depth events have the same indicator almost surely. -/
theorem literalCutoffDepthEvent_ae_eq (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (C1 alpha : ℝ) (m : ℤ) (y : Vec d) :
    literalCutoffDepthEvent hP nu C1 alpha m y =ᵐ[P.toMeasure]
      cutoffDepthEvent hP nu C1 alpha m y := by
  filter_upwards [ae_signed_literalOneSignDepth_eq hP nu C1 alpha m y] with j hj
  exact congrArg₂ (fun (a b : ℕ∞) => a < ⊤ ∧ b < ⊤) hj.1 hj.2

/-- The literal depth is covariant sample by sample. -/
theorem literalCutoffDepth_translate (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (C1 alpha : ℝ) (kC : ℕ) (m : ℤ) (y v : Vec d)
    (j : ShellSequence d) :
    literalCutoffDepth hP nu C1 alpha kC m (y + v) j =
      literalCutoffDepth hP nu C1 alpha kC m y (ShellField.translateSequence v j) := by
  classical
  have he : ShellField.translateSequence (y + v) j =
      ShellField.translateSequence y (ShellField.translateSequence v j) := by
    funext n
    apply ShellField.ext
    intro x
    simp only [ShellField.translateSequence, ShellField.translate_apply, add_assoc]
  let F (j' : ShellSequence d) : ℕ :=
    let a := literalOneSignDepth hP nu C1 alpha m j'
    let b := literalOneSignDepth hP nu C1 alpha m (ShellField.negateSequence j')
    if a < ⊤ ∧ b < ⊤ then max a.toNat b.toNat + kC + 3 else kC + 3
  exact congrArg F he

/-- The probability and tail bounds are for the literal depth and its common
finite-depth event. The cutoff and viscosity enter after the constants. -/
theorem literalCutoffDepth_full_tail (d : ℕ) (cstar : ℝ) (hcs : 0 < cstar)
    (kC : ℕ) (hkC : 11 ≤ kC) (C1 : ℝ) (hC1 : 2 ≤ C1) :
    ∃ C gamma0 : ℝ, 1 ≤ C ∧ 0 < gamma0 ∧
      ∀ {gamma : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
        (hP : ShellLaw d gamma cstar P), gamma ≤ gamma0 →
        ∀ (nu : {v : ℝ // 0 < v}) (alpha : ℝ), 0 < alpha →
          alpha ≤ 1 - C * Real.sqrt gamma → ∀ (m : ℤ) (y : Vec d),
          P.toMeasure (literalCutoffDepthEvent hP nu C1 alpha m y) = 1 ∧
            ∀ N : ℕ, P.toMeasure {j | N ≤ literalCutoffDepth hP nu C1 alpha kC m y j} ≤
              ENNReal.ofReal (C * Real.exp (-((1 - alpha) ^ 2 * ((N : ℝ) - C)) / (C * gamma))) := by
  obtain ⟨C, gamma0, hC, hg, h⟩ := cutoffDepth_full_tail d cstar hcs kC hkC C1 hC1
  refine ⟨C, gamma0, hC, hg, ?_⟩
  intro gamma P hP hγ nu alpha hα hαC m y
  obtain ⟨hfull, htail⟩ := h hP hγ nu alpha hα hαC m y
  refine ⟨(measure_congr (literalCutoffDepthEvent_ae_eq hP nu C1 alpha m y)).trans hfull,
    fun N => ?_⟩
  refine le_trans (le_of_eq (measure_congr ?_)) (htail N)
  filter_upwards [literalCutoffDepth_ae_eq hP nu C1 alpha kC m y] with j hj
  simp only [hj]

end SpontaneousStochasticity.CutoffRegularity
