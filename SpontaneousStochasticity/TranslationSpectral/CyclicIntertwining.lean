module

public import SpontaneousStochasticity.TranslationSpectral.CyclicRepresentation
public import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! # Multiplication on scalar spectral spaces

The cyclic isometry intertwines the unitary action with multiplication by the
characters. This identity extends from characters to all square-integrable
symbols.
-/

public section

namespace SpontaneousStochasticity.TranslationSpectral

open MeasureTheory BoundedContinuousFunction
open scoped ENNReal ComplexInnerProductSpace ComplexConjugate

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Multiplication by a bounded symbol on a scalar L² space. -/
noncomputable def shellLpMultiply (μ : Measure E) (m : Lp ℂ ∞ μ) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  ContinuousLinearMap.mul ℂ ℂ |>.holderL μ ∞ 2 2 <| m

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem ae_shellLpMultiply (μ : Measure E) (m : Lp ℂ ∞ μ) (g : Lp ℂ 2 μ) :
    (shellLpMultiply μ m g : E → ℂ) =ᵐ[μ] fun ξ => m ξ * g ξ :=
  (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) m g

omit [CompleteSpace H] in
/-- Two continuous linear maps defined on a scalar spectral space agree if
they agree on its characters. -/
theorem shellCharacterLp_ext {μ : Measure E} [IsFiniteMeasure μ]
    {F G : Lp ℂ 2 μ →L[ℂ] H} (h : ∀ x, F (shellCharacterLp μ x) = G (shellCharacterLp μ x)) :
    F = G := by
  ext v
  apply DenseRange.induction_on (p := fun v => F v = G v) (denseRange_shellCharacters μ) v
  · exact isClosed_eq F.continuous G.continuous
  · intro l
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, h]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem innerProbChar_add (x y ξ : E) :
    innerProbChar (x + y) ξ = innerProbChar x ξ * innerProbChar y ξ := by
  simp only [innerProbChar_apply, ← Complex.exp_add, inner_add_right, Complex.ofReal_add, add_mul]

omit [FiniteDimensional ℝ E] in
private theorem shellLpMultiply_character (μ : Measure E) [IsFiniteMeasure μ] (x y : E) :
    shellLpMultiply μ (BoundedContinuousFunction.toLp ∞ μ ℂ (innerProbChar x))
      (shellCharacterLp μ y) = shellCharacterLp μ (x + y) := by
  apply Lp.ext
  filter_upwards [ae_shellLpMultiply μ (BoundedContinuousFunction.toLp ∞ μ ℂ (innerProbChar x))
    (shellCharacterLp μ y), BoundedContinuousFunction.coeFn_toLp ∞ μ ℂ (innerProbChar x),
    ae_shellCharacterLp μ y, ae_shellCharacterLp μ (x + y)] with ξ h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, innerProbChar_add]

variable (U : E → H ≃ₗᵢ[ℂ] H)
  (hzero : ∀ v, U 0 v = v) (hadd : ∀ x y v, U (x + y) v = U x (U y v))
  (f : H) (hcont : Continuous fun x => U x f)

/-- Translations act as multiplication by the characters in cyclic coordinates. -/
theorem unitaryCyclicIsometry_intertwines (x : E)
    (g : Lp ℂ 2 (unitaryCoefficientMeasure U hzero hadd f hcont : Measure E)) :
    U x (unitaryCyclicIsometry U hzero hadd f hcont g) =
      unitaryCyclicIsometry U hzero hadd f hcont
        (shellLpMultiply _ (BoundedContinuousFunction.toLp ∞ _ ℂ (innerProbChar x)) g) := by
  let μ : Measure E := unitaryCoefficientMeasure U hzero hadd f hcont
  let J := (unitaryCyclicIsometry U hzero hadd f hcont).toContinuousLinearMap
  let T := (U x).toContinuousLinearEquiv.toContinuousLinearMap
  let M := shellLpMultiply μ (BoundedContinuousFunction.toLp ∞ μ ℂ (innerProbChar x))
  have he : T.comp J = J.comp M := by
    apply shellCharacterLp_ext
    intro y
    change U x (unitaryCyclicIsometry U hzero hadd f hcont (shellCharacterLp μ y)) =
      unitaryCyclicIsometry U hzero hadd f hcont (M (shellCharacterLp μ y))
    rw [show M (shellCharacterLp μ y) = shellCharacterLp μ (x + y) from
      shellLpMultiply_character μ x y]
    simp only [μ, unitaryCyclicIsometry_character, hadd]
  exact congrArg (fun L : Lp ℂ 2 μ →L[ℂ] H => L g) he

/-- The diagonal coefficient of a vector given in cyclic coordinates is the
Fourier transform of its squared modulus against the cyclic measure. -/
theorem inner_unitaryCyclicIsometry (x : E)
    (g : Lp ℂ 2 (unitaryCoefficientMeasure U hzero hadd f hcont : Measure E)) :
    ⟪unitaryCyclicIsometry U hzero hadd f hcont g,
      U x (unitaryCyclicIsometry U hzero hadd f hcont g)⟫ =
      charFun ((unitaryCoefficientMeasure U hzero hadd f hcont : Measure E).withDensity
        (fun ξ => ‖g ξ‖ₑ ^ (2 : ℕ))) x := by
  let μ : Measure E := unitaryCoefficientMeasure U hzero hadd f hcont
  rw [unitaryCyclicIsometry_intertwines, LinearIsometry.inner_map_map, L2.inner_def,
    charFun_eq_integral_innerProbChar,
    integral_withDensity_eq_integral_toReal_smul₀ ((Lp.aestronglyMeasurable g).enorm.pow_const _)
      (ae_of_all _ fun _ => ENNReal.pow_lt_top enorm_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_shellLpMultiply μ (BoundedContinuousFunction.toLp ∞ μ ℂ (innerProbChar x)) g,
    BoundedContinuousFunction.coeFn_toLp ∞ μ ℂ (innerProbChar x)] with ξ h₁ h₂
  rw [h₁, h₂, RCLike.inner_apply', ENNReal.toReal_pow, toReal_enorm, Complex.real_smul,
    Complex.ofReal_pow]
  rw [mul_left_comm, mul_comm (conj (g ξ)) (g ξ), Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_pow, mul_comm]

end SpontaneousStochasticity.TranslationSpectral
