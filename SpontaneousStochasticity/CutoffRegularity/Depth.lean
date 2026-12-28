module

public import SpontaneousStochasticity.CutoffRegularity.Separation
public import SpontaneousStochasticity.CoarseObservables.Model
public import SpontaneousStochasticity.Gauge.Cutoff
import SpontaneousStochasticity.Model.OmegaReg.Measurable

/-! # The common signed depth at a translated cube

The depth uses the same tolerance and the same offset for both signs.
On the complement of the event of finite signed depths it takes a
prescribed value.
-/

public section

namespace SpontaneousStochasticity.CutoffRegularity

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Provider.Regularity Homogenization MeasureTheory

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The exact tests on regular samples. The infinite extension is used to
describe the event on the whole sample space. -/
@[expose] noncomputable def oneSignDepth (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (C1 alpha : ℝ) (m : ℤ) (j : ShellSequence d) : ℕ∞ := by
  classical
  exact if hj : j ∈ OmegaReg d gamma then
    separationDepth (CoarseObservables.cutoffABKModel P hP nu) (stepOneDelta C1 alpha) m
      (Gauge.cutoffSampleOfOmegaReg (CoarseObservables.cutoffABKModel P hP nu).shellPrefix.gamma_pos
        ⟨j, hj⟩)
    else ⊤

/-- The event in the grid lemma, for fixed translation, depth parameters, and viscosity. -/
@[expose] def cutoffDepthEvent (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (C1 alpha : ℝ) (m : ℤ) (y : Vec d) : Set (ShellSequence d) :=
  {j | let j' := ShellField.translateSequence y j
       oneSignDepth hP nu C1 alpha m j' < ⊤ ∧
         oneSignDepth hP nu C1 alpha m (ShellField.negateSequence j') < ⊤}

/-- The maximum of the finite signed depths, increased by the common Step 1
offset. The fallback is the offset itself. -/
@[expose] noncomputable def cutoffDepth (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (C1 alpha : ℝ) (kC : ℕ) (m : ℤ)
    (y : Vec d) (j : ShellSequence d) : ℕ := by
  classical
  let j' := ShellField.translateSequence y j
  let a := oneSignDepth hP nu C1 alpha m j'
  let b := oneSignDepth hP nu C1 alpha m (ShellField.negateSequence j')
  exact if a < ⊤ ∧ b < ⊤ then max a.toNat b.toNat + kC + 3 else kC + 3

private theorem measurable_omegaRegCutoff (hg : 0 < gamma) :
    Measurable (Gauge.cutoffSampleOfOmegaReg (d := d) hg) := by
  refine (MeasurableEmbedding.subtype_coe (Cutoff.measurableSet_lowerTailGoodSet d)
    ).measurable_comp_iff.mp ?_
  exact measurable_subtype_coe

/-- Measurability of the one-sign selection, including its extension. -/
theorem measurable_oneSignDepth (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (C1 alpha : ℝ) (m : ℤ) :
    Measurable (oneSignDepth hP nu C1 alpha m) := by
  classical
  let M := CoarseObservables.cutoffABKModel P hP nu
  let f := separationDepth M (stepOneDelta C1 alpha) m ∘
    Gauge.cutoffSampleOfOmegaReg M.shellPrefix.gamma_pos
  have hf : Measurable f := (measurable_separationDepth M _ _).comp
    (measurable_omegaRegCutoff M.shellPrefix.gamma_pos)
  let A := OmegaReg d gamma
  have hA : MeasurableSet A := Model.omegaReg_measurableSet gamma
  intro s hs
  have he : oneSignDepth hP nu C1 alpha m ⁻¹' s =
      Subtype.val '' (f ⁻¹' s) ∪ (if (⊤ : ℕ∞) ∈ s then Aᶜ else ∅) := by
    ext j
    by_cases hj : j ∈ A
    · have hJ : j ∈ OmegaReg d gamma := hj
      have hcompl : j ∉ (if (⊤ : ℕ∞) ∈ s then Aᶜ else ∅) := by
        split_ifs
        · exact fun h => h hj
        · exact Set.notMem_empty _
      rw [Set.mem_union, or_iff_left hcompl]
      change (if h : j ∈ OmegaReg d gamma then f ⟨j, h⟩ else ⊤) ∈ s ↔ _
      rw [dite_eq_left hJ]
      exact ⟨fun h => ⟨⟨j, hj⟩, h, rfl⟩, by rintro ⟨⟨_, hi⟩, h, rfl⟩; exact h⟩
    · have himage : j ∉ Subtype.val '' (f ⁻¹' s) := by
        rintro ⟨i, _, rfl⟩
        exact hj i.2
      rw [Set.mem_union, or_iff_right himage]
      change (if h : j ∈ OmegaReg d gamma then f ⟨j, h⟩ else ⊤) ∈ s ↔ _
      rw [dite_eq_right (show j ∉ OmegaReg d gamma from hj)]
      split_ifs with ht
      · exact iff_of_true ht hj
      · exact iff_of_false ht (Set.notMem_empty _)

  rw [he]
  refine ((MeasurableEmbedding.subtype_coe hA).measurableSet_image.mpr (hf hs)).union ?_
  split_ifs
  · exact hA.compl
  · exact MeasurableSet.empty

/-- The common event is measurable at every center. -/
theorem measurableSet_cutoffDepthEvent (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (C1 alpha : ℝ) (m : ℤ) (y : Vec d) :
    MeasurableSet (cutoffDepthEvent hP nu C1 alpha m y) :=
  let ht := ShellField.measurable_translateSequence y
  let hZ := measurable_oneSignDepth hP nu C1 alpha m
  have hI : MeasurableSet (Set.Iio (⊤ : ℕ∞)) := MeasurableSet.of_discrete
  ((hZ.comp ht) hI).inter ((hZ.comp (ShellField.measurable_negateSequence.comp ht)) hI)

/-- The random variable defined in the paper is measurable on the shell space. -/
theorem measurable_cutoffDepth (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (C1 alpha : ℝ) (kC : ℕ) (m : ℤ) (y : Vec d) :
    Measurable (cutoffDepth hP nu C1 alpha kC m y) := by
  classical
  let ht := ShellField.measurable_translateSequence y
  let hZ := measurable_oneSignDepth hP nu C1 alpha m
  have hpos := (Measurable.of_discrete (f := ENat.toNat)).comp (hZ.comp ht)
  have hneg := (Measurable.of_discrete (f := ENat.toNat)).comp
    (hZ.comp (ShellField.measurable_negateSequence.comp ht))
  exact (((hpos.max hneg).add_const kC).add_const 3).ite
    (measurableSet_cutoffDepthEvent hP nu C1 alpha m y) measurable_const

/-- Translation covariance holds on the whole shell space, with the same
fallback on the exceptional samples. -/
theorem cutoffDepth_translate (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (C1 alpha : ℝ) (kC : ℕ) (m : ℤ) (y v : Vec d)
    (j : ShellSequence d) :
    cutoffDepth hP nu C1 alpha kC m (y + v) j =
      cutoffDepth hP nu C1 alpha kC m y (ShellField.translateSequence v j) := by
  classical
  have he : ShellField.translateSequence (y + v) j =
      ShellField.translateSequence y (ShellField.translateSequence v j) := by
    funext n
    apply ShellField.ext
    intro x
    simp only [ShellField.translateSequence, ShellField.translate_apply, add_assoc]
  let F (i : ShellSequence d) : ℕ :=
    let a := oneSignDepth hP nu C1 alpha m i
    let b := oneSignDepth hP nu C1 alpha m (ShellField.negateSequence i)
    if a < ⊤ ∧ b < ⊤ then max a.toNat b.toNat + kC + 3 else kC + 3
  exact congrArg F he

end SpontaneousStochasticity.CutoffRegularity
