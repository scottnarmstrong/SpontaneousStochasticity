module

public import SpontaneousStochasticity.Sharp.Spectrum.Moments
public import SpontaneousStochasticity.Sharp.Spectrum.Projection
public import SpontaneousStochasticity.Sharp.Spectrum.Generators
import Algsuperdiff.Section3.Provider.BadEvents.IncrementBridge
import Algsuperdiff.Section3.Provider.Stream.ShellBounds
import Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz.MatrixNorms

/-! # The square-integrable coordinate derivatives of a shell -/

public section

namespace SpontaneousStochasticity.Sharp.Spectrum

open Homogenization Homogenization.Book.Ch02 MeasureTheory Filter Riesz TranslationSpectral
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Provider.BadEvents
open Algsuperdiff.Section3.Provider.Stream
open scoped ENNReal Topology Matrix.Norms.Elementwise

noncomputable section

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem smul_basis_mem_cube (l : Fin d) {t : ℝ}
    (ht : t ∈ Set.Ioo (-(1/2 : ℝ)) (1/2)) :
    t • basisVec l ∈ openCubeSet (originCube d 0) := by
  rw [mem_openCubeSet_originCube_iff]
  intro a
  simp only [zpow_zero, mul_one, Pi.smul_apply, basisVec_apply, smul_eq_mul]
  split <;> simp_all [Set.mem_Ioo]

/-- At every spatial point in the unit cube the first coordinate derivatives
are controlled by the Gaussian-tail observable. -/
theorem derivative_entry_le_observable (hd : 1 ≤ d) (j : ShellSequence d)
    {x : Vec d} (hx : x ∈ openCubeSet (originCube d 0)) (l a i : Fin d) :
    |(j 0).deriv x (basisVec l) a i| ≤ ShellField.j2Observable d (j 0) := by
  have h : |(j 0).deriv x (basisVec l) a i| ≤
      ShellField.matrixDerivativeNorm ((j 0).deriv x) :=
    (abs_entry_le_matrixOperatorNorm _ a i).trans
      (ShellField.matrixOperatorNorm_apply_le_matrixDerivativeNorm _ _
        (basis_vecNorm_eq_one l).le)
  have hb := unitCubeDerivNorm_add_unitCubeSecondDerivNorm_le_j2Observable hd (j 0)
  linarith [matrixDerivativeNorm_deriv_le_unitCubeDerivNorm (j 0) hx,
    ShellField.unitCubeSecondDerivNorm_nonneg (j 0)]

private theorem measurable_derivative_entry (x : Vec d) (l a i : Fin d) :
    Measurable (fun j : ShellSequence d => ((j 0).deriv x (basisVec l) a i : ℂ)) := by
  have h : Continuous (fun j : ShellField d => j.deriv x (basisVec l) a i) :=
    (continuous_apply i).comp ((continuous_apply a).comp
      ((ShellField.continuous_eval_deriv x).clm_apply continuous_const))
  exact Complex.continuous_ofReal.measurable.comp
    (h.measurable.comp ShellField.measurable_zeroShellMap)

private theorem memLp_derivative_entry (hP : ShellLaw d γ cstar P) (hd : 1 ≤ d)
    (l a i : Fin d) :
    MemLp (fun j : ShellSequence d => ((j 0).deriv 0 (basisVec l) a i : ℂ))
      2 P.toMeasure := by
  have hzero : (0 : Vec d) ∈ openCubeSet (originCube d 0) := by
    simp [mem_openCubeSet_originCube_iff]
  have hi := (observable_moment hP (n := 2) (by norm_num)).1
  apply (memLp_two_iff_integrable_sq_norm
    (measurable_derivative_entry 0 l a i).aestronglyMeasurable).mpr
  refine hi.mono' ((measurable_derivative_entry 0 l a i).norm.pow_const 2).aestronglyMeasurable ?_
  exact ae_of_all _ fun j => by
    rw [Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (derivative_entry_le_observable hd j hzero l a i) _

/-- The complex L² representative of a first coordinate derivative. -/
def derivativeEntryL2 (hP : ShellLaw d γ cstar P) (hd : 1 ≤ d) (l a i : Fin d) :
    Lp ℂ 2 P.toMeasure :=
  (memLp_derivative_entry hP hd l a i).toLp _

/-- The square-integrable derivative class represents the literal derivative. -/
theorem ae_derivativeEntryL2 (hP : ShellLaw d γ cstar P) (hd : 1 ≤ d) (l a i : Fin d) :
    (derivativeEntryL2 hP hd l a i : ShellSequence d → ℂ) =ᵐ[P.toMeasure]
      fun j => ((j 0).deriv 0 (basisVec l) a i : ℂ) :=
  (memLp_derivative_entry hP hd l a i).coeFn_toLp

private theorem toTuple_single (l : Fin d) (t : ℝ) :
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
      (t • EuclideanSpace.single l (1 : ℝ)) = t • basisVec l := by
  funext a
  simp [basisVec, PiLp.single_apply, Pi.single_apply]

private theorem hasDerivAt_entry_ray (j : ShellSequence d) (l a i : Fin d) (t : ℝ) :
    HasDerivAt (fun u : ℝ => (j 0 (u • basisVec l) a i : ℂ))
      ((j 0).deriv (t • basisVec l) (basisVec l) a i : ℂ) t := by
  have h := (hasFDerivAt_entry (j 0) a i (t • basisVec l)).comp_hasDerivAt t
    ((hasDerivAt_id t).smul_const (basisVec l))
  have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h
  convert hc using 1
  · funext u
    rfl
  · simp only [one_smul, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
    rfl

/-- The translation generator applied to a shell matrix entry is the
corresponding first coordinate derivative. -/
theorem column_generator (hP : ShellLaw d γ cstar P) (hd : 1 ≤ d) (l a i : Fin d) :
    ∃ hm : MemLp (fun ξ : EuclideanSpace ℝ (Fin d) => (ξ l : ℂ) * Complex.I)
      2 (shellSpectralMeasure hP
        (rieszComplexCoordinate a (shellForcingL2 hP 0 (basisVec i) (basis_vecNorm_eq_one i))) :
          Measure (EuclideanSpace ℝ (Fin d))),
      derivativeEntryL2 hP hd l a i = shellSpectralApply hP
        (rieszComplexCoordinate a (shellForcingL2 hP 0 (basisVec i) (basis_vecNorm_eq_one i))) _ hm := by
  let F := rieszComplexCoordinate a
    (shellForcingL2 hP 0 (basisVec i) (basis_vecNorm_eq_one i))
  refine shellSpectralApply_generator hP l F (derivativeEntryL2 hP hd l a i) ?_
  refine tendsto_shell_difference_quotient hP l F (derivativeEntryL2 hP hd l a i)
    (fun j t => (j 0 (t • basisVec l) a i : ℂ))
    (fun j t => ((j 0).deriv (t • basisVec l) (basisVec l) a i : ℂ))
    (fun j => ShellField.j2Observable d (j 0))
    (observable_moment hP (n := 2) (by norm_num)).1
    (fun j t => hasDerivAt_entry_ray j l a i t) ?_ ?_ ?_
  · intro j t ht
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact derivative_entry_le_observable hd j (smul_basis_mem_cube l ht) l a i
  · intro t
    rw [shellEuclideanTranslation, toTuple_single]
    exact (ae_shellTranslation hP (t • basisVec l) F).trans
      (((Shell.measurePreserving_translate hP (t • basisVec l)).quasiMeasurePreserving.ae_eq_comp
        (ae_column_coordinate hP a i)).mono fun j hj => by
          simpa only [Function.comp_apply, ShellField.translateSequence_apply,
            ShellField.translate_apply, zero_add] using hj)
  · simpa only [zero_smul] using ae_derivativeEntryL2 hP hd l a i

/-- The drift as a complex square-integrable random variable. -/
@[expose] def driftL2 (hP : ShellLaw d γ cstar P) (hd : 1 ≤ d) (i : Fin d) : Lp ℂ 2 P.toMeasure :=
  ∑ a : Fin d, derivativeEntryL2 hP hd a a i

/-- The drift class is represented by the real column divergence. -/
theorem ae_driftL2 (hP : ShellLaw d γ cstar P) (hd : 1 ≤ d) (i : Fin d) :
    (driftL2 hP hd i : ShellSequence d → ℂ) =ᵐ[P.toMeasure]
      fun j => (drift j 0 i : ℂ) := by
  filter_upwards [Lp.coeFn_finsetSum (s := Finset.univ) (fun a => derivativeEntryL2 hP hd a a i),
    ae_all_iff.2 (fun a => ae_derivativeEntryL2 hP hd a a i)] with j h₁ h₂
  change (∑ a : Fin d, derivativeEntryL2 hP hd a a i) j = _
  rw [h₁, Finset.sum_apply]
  simp only [h₂, drift, Complex.ofReal_sum]

/-- Each complex drift derivative is the contraction of the second derivative
of the stream matrix. -/
@[expose] def driftDerivative (j : ShellSequence d) (x : Vec d) (l i : Fin d) : ℂ :=
  ∑ a : Fin d, ((j 0).secondDeriv x (basisVec l) (basisVec a) a i : ℂ)

theorem measurable_driftDerivative (x : Vec d) (l i : Fin d) :
    Measurable (fun j : ShellSequence d => driftDerivative j x l i) := by
  unfold driftDerivative
  apply Finset.measurable_sum
  intro a _
  have h : Continuous (fun j : ShellField d =>
      j.secondDeriv x (basisVec l) (basisVec a) a i) :=
    (continuous_apply i).comp ((continuous_apply a).comp
      (((ShellField.continuous_eval_secondDeriv x).clm_apply continuous_const).clm_apply
        continuous_const))
  exact Complex.continuous_ofReal.measurable.comp
    (h.measurable.comp ShellField.measurable_zeroShellMap)

/-- The second derivative part of the unit cube observable bounds the
derivative of each drift component. -/
theorem driftDerivative_le_observable (hd : 1 ≤ d) (j : ShellSequence d)
    {x : Vec d} (hx : x ∈ openCubeSet (originCube d 0)) (l i : Fin d) :
    ‖driftDerivative j x l i‖ ≤ (d : ℝ) * ShellField.j2Observable d (j 0) := by
  unfold driftDerivative
  calc
    _ ≤ ∑ a : Fin d, ‖((j 0).secondDeriv x (basisVec l) (basisVec a) a i : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : Fin d, ShellField.matrixSecondDerivativeNorm ((j 0).secondDeriv x) :=
      Finset.sum_le_sum fun a _ => by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (abs_entry_le_matrixOperatorNorm _ a i).trans
          ((ShellField.matrixOperatorNorm_apply_le_matrixDerivativeNorm _ _
            (basis_vecNorm_eq_one a).le).trans
            (ShellField.matrixDerivativeNorm_apply_le_matrixSecondDerivativeNorm _ _
              (basis_vecNorm_eq_one l).le))
    _ = (d : ℝ) * ShellField.matrixSecondDerivativeNorm ((j 0).secondDeriv x) := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      linarith [matrixSecondDerivativeNorm_secondDeriv_le_unitCubeSecondDerivNorm (j 0) hx,
        unitCubeDerivNorm_add_unitCubeSecondDerivNorm_le_j2Observable hd (j 0),
        ShellField.unitCubeDerivNorm_nonneg (j 0)]

private theorem memLp_driftDerivative (hP : ShellLaw d γ cstar P) (hd : 1 ≤ d)
    (l i : Fin d) :
    MemLp (fun j => driftDerivative j 0 l i) 2 P.toMeasure := by
  have hzero : (0 : Vec d) ∈ openCubeSet (originCube d 0) := by
    simp [mem_openCubeSet_originCube_iff]
  have hi := (observable_moment hP (n := 2) (by norm_num)).1.const_mul ((d : ℝ)^2)
  apply (memLp_two_iff_integrable_sq_norm
    (measurable_driftDerivative 0 l i).aestronglyMeasurable).mpr
  refine hi.mono' ((measurable_driftDerivative 0 l i).norm.pow_const 2).aestronglyMeasurable ?_
  exact ae_of_all _ fun j => by
    rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (driftDerivative_le_observable hd j hzero l i) _

/-- The L² class of the coordinate derivative of the drift. -/
def driftDerivativeL2 (hP : ShellLaw d γ cstar P) (hd : 1 ≤ d) (l i : Fin d) :
    Lp ℂ 2 P.toMeasure := (memLp_driftDerivative hP hd l i).toLp _

theorem ae_driftDerivativeL2 (hP : ShellLaw d γ cstar P) (hd : 1 ≤ d) (l i : Fin d) :
    (driftDerivativeL2 hP hd l i : ShellSequence d → ℂ) =ᵐ[P.toMeasure]
      fun j => driftDerivative j 0 l i :=
  (memLp_driftDerivative hP hd l i).coeFn_toLp

private theorem hasDerivAt_drift_ray (j : ShellSequence d) (l i : Fin d) (t : ℝ) :
    HasDerivAt (fun u : ℝ => (drift j (u • basisVec l) i : ℂ))
      (driftDerivative j (t • basisVec l) l i) t := by
  simp only [drift, driftDerivative, Complex.ofReal_sum]
  apply HasDerivAt.fun_sum
  intro a _
  have h := (hasFDerivAt_deriv_entry (j 0) a a i (t • basisVec l)).comp_hasDerivAt t
    ((hasDerivAt_id t).smul_const (basisVec l))
  have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h
  convert hc using 1
  · funext u
    rfl
  · simp only [one_smul, Complex.ofRealCLM_apply]
    rfl

/-- The translation generator applied to the drift is its spatial derivative. -/
theorem drift_generator (hP : ShellLaw d γ cstar P) (hd : 1 ≤ d) (l i : Fin d) :
    ∃ hm : MemLp (fun ξ : EuclideanSpace ℝ (Fin d) => (ξ l : ℂ) * Complex.I)
      2 (shellSpectralMeasure hP (driftL2 hP hd i) : Measure (EuclideanSpace ℝ (Fin d))),
      driftDerivativeL2 hP hd l i =
        shellSpectralApply hP (driftL2 hP hd i) _ hm := by
  refine shellSpectralApply_generator hP l (driftL2 hP hd i) (driftDerivativeL2 hP hd l i) ?_
  have hi := (observable_moment hP (n := 2) (by norm_num)).1.const_mul ((d : ℝ)^2)
  have hM : Integrable (fun j : ShellSequence d => ((d : ℝ) *
      ShellField.j2Observable d (j 0)) ^ 2) P.toMeasure := by
    simpa only [mul_pow] using hi
  refine tendsto_shell_difference_quotient hP l (driftL2 hP hd i) (driftDerivativeL2 hP hd l i)
    (fun j t => (drift j (t • basisVec l) i : ℂ))
    (fun j t => driftDerivative j (t • basisVec l) l i)
    (fun j => (d : ℝ) * ShellField.j2Observable d (j 0)) hM
    (fun j t => hasDerivAt_drift_ray j l i t) ?_ ?_ ?_
  · intro j t ht
    exact driftDerivative_le_observable hd j (smul_basis_mem_cube l ht) l i
  · intro t
    rw [shellEuclideanTranslation, toTuple_single]
    exact (ae_shellTranslation hP (t • basisVec l) (driftL2 hP hd i)).trans
      (((Shell.measurePreserving_translate hP (t • basisVec l)).quasiMeasurePreserving.ae_eq_comp
        (ae_driftL2 hP hd i)).mono fun j hj => by
          simpa only [Function.comp_apply, drift_translate, zero_add] using hj)
  · simpa only [zero_smul] using ae_driftDerivativeL2 hP hd l i

end
end SpontaneousStochasticity.Sharp.Spectrum
