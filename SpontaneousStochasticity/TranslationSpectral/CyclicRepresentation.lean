module

public import SpontaneousStochasticity.TranslationSpectral.ScalarResolution
public import SpontaneousStochasticity.TranslationSpectral.CharacterDensity
import Mathlib.Analysis.Normed.Operator.Extend

/-! # The cyclic representation of one unitary orbit

Fourier characters span a dense subspace in L² of the scalar coefficient
measure. Their Gram matrix agrees with that of the corresponding orbit
vectors, so the character-to-orbit map extends isometrically.
-/

public section

namespace SpontaneousStochasticity.TranslationSpectral

open MeasureTheory BoundedContinuousFunction
open scoped ComplexInnerProductSpace ComplexConjugate

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (U : E → H ≃ₗᵢ[ℂ] H)
  (hzero : ∀ v, U 0 v = v) (hadd : ∀ x y v, U (x + y) v = U x (U y v))
  (f : H) (hcont : Continuous fun x => U x f)

/-- The unique scalar coefficient measure of the orbit of `f`. -/
noncomputable def unitaryCoefficientMeasure : FiniteMeasure E :=
  (existsUnique_unitaryCoefficientMeasure U hzero hadd f hcont).exists.choose

/-- Characterization of the scalar spectral measure in the positive phase convention. -/
theorem charFun_unitaryCoefficientMeasure (x : E) :
    charFun (unitaryCoefficientMeasure U hzero hadd f hcont : Measure E) x = ⟪f, U x f⟫ :=
  congrFun (existsUnique_unitaryCoefficientMeasure U hzero hadd f hcont).exists.choose_spec x

/-- The diagonal coefficient measure has total mass `‖f‖²`. -/
theorem unitaryCoefficientMeasure_real_univ :
    (unitaryCoefficientMeasure U hzero hadd f hcont : Measure E).real Set.univ = ‖f‖ ^ 2 := by
  have h := charFun_unitaryCoefficientMeasure U hzero hadd f hcont (0 : E)
  rw [charFun_zero, hzero, inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact h

omit [FiniteDimensional ℝ E] in
private theorem inner_shellCharacterLp (ν : FiniteMeasure E) (x y : E) :
    ⟪shellCharacterLp (ν : Measure E) x, shellCharacterLp (ν : Measure E) y⟫ =
      charFun (ν : Measure E) (y - x) := by
  rw [L2.inner_def, charFun_eq_integral_innerProbChar]
  apply integral_congr_ae
  filter_upwards [ae_shellCharacterLp (ν : Measure E) x, ae_shellCharacterLp (ν : Measure E) y]
    with ξ hx hy
  rw [RCLike.inner_apply', hx, hy]
  simp only [innerProbChar_apply, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    ← Complex.exp_add, inner_sub_right, Complex.ofReal_sub]
  congr 1
  ring

private theorem inner_unitaryOrbit (x y : E) :
    ⟪U x f, U y f⟫ =
      ⟪shellCharacterLp (unitaryCoefficientMeasure U hzero hadd f hcont : Measure E) x,
        shellCharacterLp (unitaryCoefficientMeasure U hzero hadd f hcont : Measure E) y⟫ := by
  rw [inner_shellCharacterLp, charFun_unitaryCoefficientMeasure]
  have hy : U y f = U x (U (y - x) f) := by rw [← hadd, add_comm x, sub_add_cancel]
  rw [hy, LinearIsometryEquiv.inner_map_map]

private theorem norm_unitaryOrbit_combination (p : E →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ (fun x => U x f) p‖ =
      ‖Finsupp.linearCombination ℂ
        (shellCharacterLp (unitaryCoefficientMeasure U hzero hadd f hcont : Measure E)) p‖ := by
  have he :
      ⟪Finsupp.linearCombination ℂ (fun x => U x f) p,
        Finsupp.linearCombination ℂ (fun x => U x f) p⟫ =
      ⟪Finsupp.linearCombination ℂ
          (shellCharacterLp (unitaryCoefficientMeasure U hzero hadd f hcont : Measure E)) p,
        Finsupp.linearCombination ℂ
          (shellCharacterLp (unitaryCoefficientMeasure U hzero hadd f hcont : Measure E)) p⟫ := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum_inner, Finsupp.inner_sum,
      inner_smul_left, inner_smul_right, inner_unitaryOrbit U hzero hadd f hcont]
  have hn := congrArg (fun z : ℂ => RCLike.re z) he
  rw [← norm_sq_eq_re_inner, ← norm_sq_eq_re_inner] at hn
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hn

/-- The isometry from L² of a scalar coefficient measure into the representation
space, taking a character at `x` to the translated vector `U x f`. -/
noncomputable def unitaryCyclicIsometry :
    Lp ℂ 2 (unitaryCoefficientMeasure U hzero hadd f hcont : Measure E) →ₗᵢ[ℂ] H :=
  (Finsupp.linearCombination ℂ (fun x => U x f)).extendOfIsometry
    (denseRange_shellCharacters _) (norm_unitaryOrbit_combination U hzero hadd f hcont)

/-- The cyclic isometry maps Fourier characters to the orbit of its defining vector. -/
theorem unitaryCyclicIsometry_character (x : E) :
    unitaryCyclicIsometry U hzero hadd f hcont
      (shellCharacterLp (unitaryCoefficientMeasure U hzero hadd f hcont : Measure E) x) = U x f := by
  unfold unitaryCyclicIsometry
  have he := LinearMap.extendOfIsometry_eq
    (Finsupp.linearCombination ℂ (fun x => U x f))
    (denseRange_shellCharacters (unitaryCoefficientMeasure U hzero hadd f hcont : Measure E))
    (norm_unitaryOrbit_combination U hzero hadd f hcont) (Finsupp.single x 1)
  simpa only [Finsupp.linearCombination_single, one_smul] using he

end SpontaneousStochasticity.TranslationSpectral
