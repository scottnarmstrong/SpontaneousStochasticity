module

public import SpontaneousStochasticity.CutoffRegularity.LiteralDepth
import SpontaneousStochasticity.CutoffRegularity.DefectMeasurable
import SpontaneousStochasticity.Model.OmegaReg.Measurable

/-! # Measurability of the literal common depth -/

public section

namespace SpontaneousStochasticity.CutoffRegularity

open Algsuperdiff Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Provider.Regularity Algsuperdiff.Section4.Support
open Homogenization MeasureTheory
open scoped ENNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem measurableSet_literalGoodEvent (M : ABKModel d) (k : ℤ)
    (s : {s : ℝ // 0 < s}) (ep : ℝ) : MeasurableSet (literalGoodEvent M k s ep) := by
  let : NeZero d := Algsuperdiff.Section3.Provider.Orlicz.neZero_of_model M
  refine ((measurableSet_eventG0 M _ k).inter (measurableSet_eventG1 M k s _)).inter ?_
  have h : Measurable fun ω : Cutoff.CutoffSample d =>
      ENNReal.ofReal (s : ℝ) *
        ∑' j : {j : ℤ // j ≤ k}, ∑' n : {n : ℤ // n ≤ j.1 - 1},
          ENNReal.ofReal (Real.rpow 3 (-(1 / 4 : ℝ) * (s : ℝ) * ((k - n.1 : ℤ) : ℝ))) *
            ⨆ v : ↥(latticeAnnulusSet d n.1 j.1 (j.1 - 1)),
              ENNReal.ofReal (annularErrorAtom M n.1 (s : ℝ)
                (Cutoff.translateCutoffSample (triadicLatticePoint n.1 v.1) ω) ^ 2) := by
    refine Measurable.const_mul (Measurable.tsum fun j => Measurable.tsum fun n => ?_) _
    refine Measurable.const_mul (Measurable.iSup fun v => ?_) _
    exact (((measurable_literal_annularErrorAtom M n.1 s.2).comp
      (Cutoff.measurable_translateCutoffSample
        (triadicLatticePoint n.1 v.1))).pow_const 2).ennreal_ofReal
  exact h measurableSet_Iic

private theorem measurable_literalErrorSup (M : ABKModel d) (k : ℤ)
    (s : {s : ℝ // 0 < s}) : Measurable (literalErrorSup M k s) := by
  let : NeZero d := Algsuperdiff.Section3.Provider.Orlicz.neZero_of_model M
  exact Measurable.iSup fun L : {L : ℤ // k ≤ L} =>
    (measurable_literal_fluxCorrectedError M L.1 k s.2).ennreal_ofReal

private theorem measurableSet_literalScaleWindows (M : ABKModel d) (delta : ℝ) (n m : ℤ) :
    MeasurableSet {ω | LiteralScaleWindows M delta n m ω} := by
  let s := (⟨stepOneSEighth, stepOneSEighth_pos⟩ : {s : ℝ // 0 < s})
  let V := ↥(latticeCubeSet d (n - 1) m)
  let t (v : V) := Cutoff.translateCutoffSample (triadicLatticePoint (n - 1) v.1)
  let G (k : ℤ) (v : V) := t v ⁻¹' literalGoodEvent M k s (stepOneSEighth * Real.sqrt delta)
  have ht (v : V) : Measurable (t v) := Cutoff.measurable_translateCutoffSample _
  have hG (k : ℤ) (v : V) : MeasurableSet (G k v) :=
    ht v (measurableSet_literalGoodEvent M k s _)
  let a := (((m - n).toNat : ℝ≥0∞) + 1)⁻¹
  have hD : Measurable fun ω => ⨆ v : V, a * ∑ k ∈ Finset.Icc n m,
      (G k v).indicator (fun j => literalErrorSup M k s (t v j)) ω := by
    refine Measurable.iSup fun v => Measurable.const_mul (Finset.measurable_sum _ fun k _ => ?_) _
    exact ((measurable_literalErrorSup M k s).comp (ht v)).indicator (hG k v)
  have hB : Measurable fun ω => ⨆ v : V, a * ∑ k ∈ Finset.Icc n m,
      (G k v)ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    refine Measurable.iSup fun v => Measurable.const_mul (Finset.measurable_sum _ fun k _ => ?_) _
    exact measurable_const.indicator (hG k v).compl
  exact (hD measurableSet_Iic).inter (hB measurableSet_Iic)

/-- The literal one-sign separation depth is measurable on the cutoff carrier. -/
theorem measurable_literalSeparationDepth (M : ABKModel d) (delta : ℝ) (m : ℤ) :
    Measurable (literalSeparationDepth M delta m) := by
  apply (Measurable.of_discrete (f := fun z : ℕ∞ => max 1 z)).comp
  apply Probability.measurable_minimalScaleEN
  intro l
  obtain h | h := le_or_gt 1 l
  · simp only [h, true_and]
    exact (measurableSet_literalScaleWindows M delta (m - (l : ℤ)) m).compl
  · simp only [not_le_of_gt h, false_and, Set.ofPred_false]
    exact MeasurableSet.empty

/-- The extension of the literal one-sign depth to the ambient shell space
is measurable, including the branch off the regularity carrier. -/
theorem measurable_literalOneSignDepth (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (C1 alpha : ℝ) (m : ℤ) :
    Measurable (literalOneSignDepth hP nu C1 alpha m) := by
  classical
  let M := CoarseObservables.cutoffABKModel P hP nu
  let e := Gauge.cutoffSampleOfOmegaReg (d := d) M.shellPrefix.gamma_pos
  let f := literalSeparationDepth M (stepOneDelta C1 alpha) m ∘ e
  have he : Measurable e :=
    (MeasurableEmbedding.subtype_coe (Cutoff.measurableSet_lowerTailGoodSet d)
      ).measurable_comp_iff.mp measurable_subtype_coe
  have hf : Measurable f := (measurable_literalSeparationDepth M _ _).comp he
  let A := OmegaReg d gamma
  have hA : MeasurableSet A := Model.omegaReg_measurableSet gamma
  have hinc := MeasurableEmbedding.subtype_coe hA
  have hm := hinc.measurable_extend hf (measurable_const (a := (⊤ : ℕ∞)))
  suffices Function.extend (Subtype.val : A → ShellSequence d) f (fun _ => ⊤) =
      literalOneSignDepth hP nu C1 alpha m by rwa [← this]
  funext j
  by_cases hj : j ∈ A
  · rw [literalOneSignDepth, dite_eq_left (show j ∈ OmegaReg d gamma from hj)]
    exact hinc.injective.extend_apply f _ ⟨j, hj⟩
  · rw [literalOneSignDepth, dite_eq_right (show j ∉ OmegaReg d gamma from hj)]
    exact Function.extend_apply' f _ _ (by rintro ⟨i, rfl⟩; exact hj i.2)

/-- The finite signed event from the paper is measurable on the shell space. -/
theorem measurableSet_literalCutoffDepthEvent (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (C1 alpha : ℝ) (m : ℤ) (y : Vec d) :
    MeasurableSet (literalCutoffDepthEvent hP nu C1 alpha m y) :=
  let ht := ShellField.measurable_translateSequence y
  let hZ := measurable_literalOneSignDepth hP nu C1 alpha m
  have hI : MeasurableSet (Set.Iio (⊤ : ℕ∞)) := MeasurableSet.of_discrete
  ((hZ.comp ht) hI).inter ((hZ.comp (ShellField.measurable_negateSequence.comp ht)) hI)

/-- The literal signed depth, at every translated cube, is measurable. -/
theorem measurable_literalCutoffDepth (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (C1 alpha : ℝ) (kC : ℕ) (m : ℤ) (y : Vec d) :
    Measurable (literalCutoffDepth hP nu C1 alpha kC m y) := by
  classical
  let ht := ShellField.measurable_translateSequence y
  let hZ := measurable_literalOneSignDepth hP nu C1 alpha m
  have hpos := (Measurable.of_discrete (f := ENat.toNat)).comp (hZ.comp ht)
  have hneg := (Measurable.of_discrete (f := ENat.toNat)).comp
    (hZ.comp (ShellField.measurable_negateSequence.comp ht))
  exact (((hpos.max hneg).add_const kC).add_const 3).ite
    (measurableSet_literalCutoffDepthEvent hP nu C1 alpha m y) measurable_const

end SpontaneousStochasticity.CutoffRegularity
