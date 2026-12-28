module

public import SpontaneousStochasticity.Compare.Equation
public import SpontaneousStochasticity.Riesz.ShellForcing
import SpontaneousStochasticity.Riesz.InvariantPotential
import SpontaneousStochasticity.CoarseObservables.Model
import Mathlib.Probability.Independence.Integration

/-! # Variance of the untruncated projected comparison field -/

public section

namespace SpontaneousStochasticity.Compare

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Homogenization Homogenization.Book.Ch02 Grad MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProductSpace BigOperators

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The vector forcing of the untruncated comparison field. -/
@[expose] noncomputable def comparisonUpperForcing (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (m h h0 : ℤ) (e : Vec d) (he : vecNorm e = 1) :
    ShellGradientL2 P :=
  (effectiveDiffusivity P hP m nu : ℝ)⁻¹ •
    ∑ k ∈ Finset.Ioc (m + h0) (m + h), Riesz.shellForcingL2 hP k e he

/-- The forcing is represented by B(0)e from the source formula. -/
theorem ae_comparisonUpperForcing (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (m h h0 : ℤ) (e : Vec d) (he : vecNorm e = 1) :
    (⇑(comparisonUpperForcing hP nu m h h0 e he) : ShellSequence d → HilbertVec d)
      =ᵐ[P.toMeasure] fun j =>
        HilbertVec.ofVec (matVecMul (Blocks.normalizedUpperBlock P hP nu m h h0 j 0) e) := by
  let s := Finset.Ioc (m + h0) (m + h)
  let q := (effectiveDiffusivity P hP m nu : ℝ)⁻¹
  let f k := Riesz.shellForcingL2 hP k e he
  have hf := (Lp.coeFn_finsetSum s f).trans <|
    eventuallyEq_sum fun k _ => Riesz.ae_shellForcingL2 hP k e he
  filter_upwards [Lp.coeFn_smul q (∑ k ∈ s, f k), hf] with j hq hf
  change (q • (∑ k ∈ s, f k) : ShellGradientL2 P) j = _
  rw [hq, Pi.smul_apply, hf, Blocks.normalizedUpperBlock, smul_matVecMul, Finset.sum_apply]
  change q • (∑ k ∈ s, HilbertVec.ofVecL d (matVecMul (j k 0) e)) =
    HilbertVec.ofVecL d (q • matVecMul (finiteShellIncrement j (m + h0) (m + h) 0) e)
  rw [map_smul, finiteShellIncrement_apply]
  congr 1
  have hsum : matVecMul (∑ k ∈ s, j k 0) e = ∑ k ∈ s, matVecMul (j k 0) e :=
    Matrix.sum_mulVec s _ e
  change (∑ k ∈ s, HilbertVec.ofVecL d (matVecMul (j k 0) e)) =
    HilbertVec.ofVecL d (matVecMul (∑ k ∈ s, j k 0) e)
  rw [hsum, map_sum]

private theorem comparison_projectedShell_measurable (hP : ShellLaw d gamma cstar P)
    (k : ℤ) (e : Vec d) (he : vecNorm e = 1) :
    comparisonProjection P (Riesz.shellForcingL2 hP k e he) ∈
      lpMeas (HilbertVec d) ℝ (shellIndexSigma ({k} : Set ℤ)) 2 P.toMeasure := by
  let I : Set ℤ := {k}
  let m : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi} :=
    ⟨shellIndexSigma (d := d) I, shellIndexSigma_le_borel I⟩
  apply Riesz.shellPotentialProjection_mem_lpMeas hP m (comparison_translate_measurable_shellIndex I)
  apply mem_lpMeas_iff_aestronglyMeasurable.mpr
  refine ⟨fun j => ShellField.originForcing e (ShellField.forgetShell (j k)), ?_,
    Riesz.ae_shellForcingL2 hP k e he⟩
  exact ((ShellField.measurable_originForcing e).comp
    (ShellField.measurable_forgetShell.comp
      (measurable_shellCoordinate_shellIndexSigma (I := I) (Set.mem_singleton k)))).stronglyMeasurable

private theorem comparison_projectedShell_inner_eq_zero (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (e : Vec d) (he : vecNorm e = 1) {k l : ℤ} (hkl : k ≠ l) :
    ⟪comparisonProjection P (Riesz.shellForcingL2 hP k e he),
      comparisonProjection P (Riesz.shellForcingL2 hP l e he)⟫_ℝ = 0 := by
  let a := comparisonProjection P (Riesz.shellForcingL2 hP k e he)
  let b := comparisonProjection P (Riesz.shellForcingL2 hP l e he)
  obtain ⟨a', ha', ha⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp
    (comparison_projectedShell_measurable hP k e he)
  obtain ⟨b', hb', hb⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp
    (comparison_projectedShell_measurable hP l e he)
  have hind := indep_shellIndexSigma_of_disjoint (CoarseObservables.cutoffABKModel P hP nu)
    (Set.disjoint_singleton.mpr hkl)
  have hind' : IndepFun a' b' P.toMeasure :=
    indep_of_indep_of_le_right (indep_of_indep_of_le_left hind ha'.measurable.comap_le)
      hb'.measurable.comap_le
  have hai : Integrable a' P.toMeasure :=
    ((Lp.memLp a).integrable (by norm_num)).congr ha
  have hbi : Integrable b' P.toMeasure :=
    ((Lp.memLp b).integrable (by norm_num)).congr hb
  have hb₀ : (∫ j, b' j ∂P.toMeasure) = 0 :=
    (integral_congr_ae hb.symm).trans (integral_eq_zero_of_mem_shellPotentialSpace hP
      (Submodule.starProjection_apply_mem _ _))
  change ⟪a, b⟫_ℝ = _
  rw [L2.inner_def]
  have heq : (fun j => ⟪a j, b j⟫_ℝ) =ᵐ[P.toMeasure] fun j => ⟪a' j, b' j⟫_ℝ := by
    filter_upwards [ha, hb] with j h₁ h₂
    exact congrArg₂ (inner ℝ) h₁ h₂
  rw [integral_congr_ae heq]
  have hf := hind'.integral_bilin hai hbi (innerSL ℝ)
  rw [hb₀, map_zero] at hf
  exact hf

/-- The variance formula, conditional on the shell moment identity, using the declaration
`Riesz.shellPotentialProjection_shellForcing_norm_sq_eq`. -/
theorem comparisonVariance_eq_norm_sq_cond
    (hMoment : ∀ {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
      (hP : ShellLaw d gamma cstar P) (k : ℤ) (e : Vec d) (he : vecNorm e = 1),
      ‖(Grad.shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule.starProjection
        (Riesz.shellForcingL2 hP k e he)‖ ^ 2 =
        (3 : ℝ) ^ (2 * gamma * (k : ℝ)) * cstar * Real.log 3)
    (hP : ShellLaw d gamma cstar P) (nu : {v : ℝ // 0 < v})
    (m h h0 : ℤ) (e : Vec d) (he : vecNorm e = 1) :
    ‖comparisonProjection P (comparisonUpperForcing hP nu m h h0 e he)‖ ^ 2 =
      comparisonVariance P hP nu m h h0 := by
  let s := Finset.Ioc (m + h0) (m + h)
  let W k := comparisonProjection P (Riesz.shellForcingL2 hP k e he)
  have hs : ‖∑ k ∈ s, W k‖ ^ 2 = ∑ k ∈ s, ‖W k‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    apply Finset.sum_congr rfl
    intro k hk
    rw [inner_sum, ← real_inner_self_eq_norm_sq]
    exact Finset.sum_eq_single_of_mem k hk fun l _ hkl =>
      comparison_projectedShell_inner_eq_zero hP nu e he hkl.symm
  have ht := (effectiveDiffusivity P hP m nu).2
  rw [comparisonUpperForcing, map_smul, map_sum, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr ht.le), mul_pow]
  change _ * ‖∑ k ∈ s, W k‖ ^ 2 = _
  rw [hs, comparisonVariance]
  simp only [W, comparisonProjection, hMoment, ← Finset.sum_mul, zpow_neg]
  change _ = cstar * Real.log 3 * ((effectiveDiffusivity P hP m nu : ℝ) ^ (2 : ℕ))⁻¹ *
    ∑ k ∈ s, (3 : ℝ) ^ (2 * gamma * (k : ℝ))
  rw [inv_pow]
  ring

end SpontaneousStochasticity.Compare
