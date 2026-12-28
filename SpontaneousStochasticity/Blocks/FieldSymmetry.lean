module

public import SpontaneousStochasticity.Blocks.RetainedSums
public import SpontaneousStochasticity.Blocks.FieldClass
public import Algsuperdiff.Section3.Cutoff.Finite
import SpontaneousStochasticity.Shell.Actions
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! # Symmetries of finite and lower-infinite shell increments -/

public section

namespace SpontaneousStochasticity.Blocks

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Filter Homogenization MeasureTheory
open scoped Matrix.Norms.Elementwise Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem retainedShellSum_eval_tendsto {b : ℤ} {omitted flip : Finset ℤ}
    (hg : 0 < gamma) (j : OmegaReg d gamma) (x : Vec d) :
    Tendsto (fun N => retainedShellPartial b omitted flip N j.1 x) atTop
      (𝓝 (retainedShellSum b omitted flip j.1 x)) := by
  rw [retainedShellSum_apply_of_omegaReg hg j]
  exact (tendstoLocallyUniformlyOn_univ.mpr
    (retainedShellPartial_tendstoLocallyUniformly hg j b omitted flip)).tendsto_at (Set.mem_univ x)

private theorem retainedShellPartial_skew (b : ℤ) (omitted flip : Finset ℤ)
    (N : ℕ) (j : ShellSequence d) (x : Vec d) (i l : Fin d) :
    retainedShellPartial b omitted flip N j x l i =
      -retainedShellPartial b omitted flip N j x i l := by
  rw [retainedShellPartial_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun n _ => by
    rw [ShellField.skew_entry (j _) x l i, smul_neg]

/-- Every realization of the signed retained sum is skew, including
the zero assigned on its divergence event. -/
theorem retainedShellSum_skew (b : ℤ) (omitted flip : Finset ℤ)
    (j : ShellSequence d) (x : Vec d) :
    (retainedShellSum b omitted flip j x).transpose = -retainedShellSum b omitted flip j x := by
  by_cases hj : ∃ f, Tendsto (fun N => retainedShellPartial b omitted flip N j) atTop (𝓝 f)
  · obtain ⟨f, hf⟩ := hj
    rw [retainedShellSum_eq_of_tendsto hf]
    ext i l
    change f x l i = -f x i l
    have ht := (continuous_eval_const x |>.tendsto f).comp hf
    have h₁ := ((continuous_apply i).comp (continuous_apply l) :
      Continuous (fun A : Mat d => A l i)).tendsto (f x) |>.comp ht
    have h₂ := (((continuous_apply l).comp (continuous_apply i) :
      Continuous (fun A : Mat d => A i l)).neg.tendsto (f x)).comp ht
    have he : (fun N => retainedShellPartial b omitted flip N j x l i) =
        fun N => -retainedShellPartial b omitted flip N j x i l :=
      funext fun N => retainedShellPartial_skew b omitted flip N j x i l
    have h₂' : Tendsto (fun N => -retainedShellPartial b omitted flip N j x i l)
        atTop (𝓝 (-f x i l)) := h₂
    have h₁' : Tendsto (fun N => retainedShellPartial b omitted flip N j x l i) atTop (𝓝 (f x l i)) := h₁
    rw [← he] at h₂'
    exact tendsto_nhds_unique h₁' h₂'
  · rw [retainedShellSum_eq_zero_of_not_convergent hj]
    simp only [ContinuousMap.zero_apply, Matrix.transpose_zero, neg_zero]

/-- Ambient measurability of the spatial realization, expressed on the
evaluation σ-algebra. -/
theorem retainedShellSum_measurable_realization (b : ℤ) (omitted flip : Finset ℤ) :
    @Measurable (ShellSequence d) (Vec d → Mat d) inferInstance MeasurableSpace.pi
      (fun j x => retainedShellSum b omitted flip j x) := by
  have hm := (measurable_retainedShellSum (d := d) b omitted flip).mono
    (Shell.restrictionSigma_le_ambient _ _) le_rfl
  exact Measurable.of_eval fun x => (continuous_eval_const x).measurable.comp hm

private theorem map_field_of_ae_transform {κ : ShellSequence d → Vec d → Mat d} (hm : @Measurable (ShellSequence d) (Vec d → Mat d) inferInstance MeasurableSpace.pi κ)
    {T : ShellSequence d → ShellSequence d} (hT : MeasurePreserving T P.toMeasure P.toMeasure)
    {F : ShellSequence d → Vec d → Mat d} (he : F =ᵐ[P.toMeasure] κ ∘ T) :
    skewFieldLaw P F = skewFieldLaw P κ := by
  unfold skewFieldLaw
  rw [Measure.map_congr he, ← Measure.map_map hm hT.measurable, hT.map_eq]

private theorem retainedShellSum_law_transform (hP : ShellLaw d gamma cstar P)
    (b : ℤ) (omitted flip : Finset ℤ)
    {T : ShellSequence d → ShellSequence d} (hT : MeasurePreserving T P.toMeasure P.toMeasure)
    (S : Vec d → Vec d) (L : Mat d →ₗ[ℝ] Mat d) (hL : Continuous L)
    (he : ∀ (j : ShellSequence d) (k : ℤ) (x : Vec d), T j k x = L (j k (S x))) :
    skewFieldLaw P (fun j x => L (retainedShellSum b omitted flip j (S x))) =
      skewFieldLaw P (fun j x => retainedShellSum b omitted flip j x) := by
  have hg : 0 < gamma := by
    obtain ⟨h, _, _, _, _, _⟩ := hP
    exact h.gamma_pos
  have hreg : ∀ᵐ j ∂P.toMeasure, j ∈ OmegaReg d gamma :=
    (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet gamma)).mpr
      (Model.omegaReg_measure_eq_one P hP)
  have hregT := hT.quasiMeasurePreserving.ae hreg
  refine map_field_of_ae_transform (retainedShellSum_measurable_realization b omitted flip) hT ?_
  filter_upwards [hreg, hregT] with j hj hjT
  funext x
  have ht := retainedShellSum_eval_tendsto (b := b) (omitted := omitted) (flip := flip) hg ⟨j, hj⟩ (S x)
  have htT := retainedShellSum_eval_tendsto (b := b) (omitted := omitted) (flip := flip) hg ⟨T j, hjT⟩ x
  have heq : (fun N => L (retainedShellPartial b omitted flip N j (S x))) =
      fun N => retainedShellPartial b omitted flip N (T j) x := by
    funext N
    simp only [retainedShellPartial_apply, map_sum, map_smul, he]
  exact tendsto_nhds_unique (heq ▸ ((hL.tendsto _).comp ht)) htT

private theorem measurePreserving_rotate (hP : ShellLaw d gamma cstar P)
    (R : Mat d) (hR : IsSignedPermutationMatrix R) :
    MeasurePreserving (ShellField.rotateSequence R hR) P.toMeasure P.toMeasure := by
  obtain ⟨_, _, _, j3, _, _⟩ := hP
  exact ⟨ShellField.measurable_rotateSequence R hR,
    congrArg ProbabilityMeasure.toMeasure (j3.hyperoctahedral R hR)⟩

private def fieldConjugation (R : Mat d) : Mat d →ₗ[ℝ] Mat d :=
  (mulRightLinearMap (Fin d) ℝ R).comp (mulLeftLinearMap (Fin d) ℝ R.transpose)

private theorem fieldConjugation_continuous (R : Mat d) : Continuous (fieldConjugation R) :=
  show Continuous (fun A : Mat d => R.transpose * A * R) from
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

/-- Sign reversal preserves the law of the retained realization. -/
theorem retainedShellSum_law_negate (hP : ShellLaw d gamma cstar P)
    (b : ℤ) (omitted flip : Finset ℤ) :
    skewFieldLaw P (fun j x => -retainedShellSum b omitted flip j x) =
      skewFieldLaw P (fun j x => retainedShellSum b omitted flip j x) := by
  exact retainedShellSum_law_transform hP b omitted flip (Shell.measurePreserving_negate hP)
    id (-LinearMap.id) continuous_id.neg (fun j k x => ShellField.negate_apply (j k) x)

/-- Hyperoctahedral conjugation preserves the law of the retained realization. -/
theorem retainedShellSum_law_rotate (hP : ShellLaw d gamma cstar P)
    (b : ℤ) (omitted flip : Finset ℤ) (R : Mat d) (hR : IsSignedPermutationMatrix R) :
    skewFieldLaw P (fun j x => R.transpose * retainedShellSum b omitted flip j (matVecMul R x) * R) =
      skewFieldLaw P (fun j x => retainedShellSum b omitted flip j x) := by
  exact retainedShellSum_law_transform hP b omitted flip (measurePreserving_rotate hP R hR)
    (matVecMul R) (fieldConjugation R) (fieldConjugation_continuous R)
    (fun j k x => ShellField.rotate_apply R hR (j k) x)

/-- Measurability of a finite increment as a process indexed by space. -/
theorem finiteShellIncrement_measurable_realization (a b : ℤ) :
    @Measurable (ShellSequence d) (Vec d → Mat d) inferInstance MeasurableSpace.pi
      (fun j x => finiteShellIncrement j a b x) := by
  let : MeasurableAdd₂ (Mat d) := inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))
  refine Measurable.of_eval fun x => ?_
  simp only [finiteShellIncrement_apply, shellReg, ShellField.forgetShell_apply]
  exact Finset.measurable_sum _ fun k _ => (ShellField.measurable_eval x).comp (measurable_pi_apply k)

private theorem finiteShellIncrement_law_transform (a b : ℤ)
    {T : ShellSequence d → ShellSequence d} (hT : MeasurePreserving T P.toMeasure P.toMeasure)
    (S : Vec d → Vec d) (L : Mat d →ₗ[ℝ] Mat d)
    (he : ∀ (j : ShellSequence d) (k : ℤ) (x : Vec d), T j k x = L (j k (S x))) :
    skewFieldLaw P (fun j x => L (finiteShellIncrement j a b (S x))) =
      skewFieldLaw P (fun j x => finiteShellIncrement j a b x) := by
  apply map_field_of_ae_transform (finiteShellIncrement_measurable_realization a b) hT
  apply Eventually.of_forall
  intro j
  funext x
  simp only [Function.comp_apply, finiteShellIncrement_apply, shellReg,
    ShellField.forgetShell_apply, map_sum, he]

/-- Sign reversal preserves the law of a finite increment. -/
theorem finiteShellIncrement_law_negate (hP : ShellLaw d gamma cstar P) (a b : ℤ) :
    skewFieldLaw P (fun j x => -finiteShellIncrement j a b x) =
      skewFieldLaw P (fun j x => finiteShellIncrement j a b x) :=
  finiteShellIncrement_law_transform a b (Shell.measurePreserving_negate hP)
    id (-LinearMap.id) (fun j k x => ShellField.negate_apply (j k) x)

/-- Hyperoctahedral conjugation preserves the law of a finite increment. -/
theorem finiteShellIncrement_law_rotate (hP : ShellLaw d gamma cstar P) (a b : ℤ)
    (R : Mat d) (hR : IsSignedPermutationMatrix R) :
    skewFieldLaw P (fun j x => R.transpose * finiteShellIncrement j a b (matVecMul R x) * R) =
      skewFieldLaw P (fun j x => finiteShellIncrement j a b x) :=
  finiteShellIncrement_law_transform a b (measurePreserving_rotate hP R hR)
    (matVecMul R) (fieldConjugation R) (fun j k x => ShellField.rotate_apply R hR (j k) x)

end SpontaneousStochasticity.Blocks
