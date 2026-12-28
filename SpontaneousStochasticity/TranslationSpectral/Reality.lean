module

public import SpontaneousStochasticity.TranslationSpectral.SpectralCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Reality of a spectral multiplier

For a real input vector the coefficient measure is invariant under frequency
reflection. In the corresponding cyclic space, conjugation of the vector is
conjugation of the symbol combined with frequency reflection.
-/

public section

namespace SpontaneousStochasticity.TranslationSpectral

open MeasureTheory BoundedContinuousFunction
open scoped ComplexInnerProductSpace ComplexConjugate

private noncomputable def conjSL : ℂ →SL[starRingEnd ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := starRingEnd ℂ
      map_add' := map_add _
      map_smul' := fun c z => map_mul (starRingEnd ℂ) c z }
    1 (fun z => by
      change ‖conj z‖ ≤ 1 * ‖z‖
      rw [Complex.norm_conj, one_mul])

/-- Pointwise complex conjugation on a complex L² space. -/
noncomputable def shellLpConjugation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    Lp ℂ 2 μ →SL[starRingEnd ℂ] Lp ℂ 2 μ :=
  conjSL.compLpL 2 μ

theorem ae_shellLpConjugation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Lp ℂ 2 μ) :
    (shellLpConjugation μ f : Ω → ℂ) =ᵐ[μ] fun j => conj (f j) := by
  unfold shellLpConjugation
  exact conjSL.coeFn_compLpL f

/-- Conjugation of both arguments conjugates the L² inner product. -/
theorem inner_shellLpConjugation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g : Lp ℂ 2 μ) :
    ⟪shellLpConjugation μ f, shellLpConjugation μ g⟫ = conj ⟪f, g⟫ := by
  rw [L2.inner_def, L2.inner_def, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [ae_shellLpConjugation μ f, ae_shellLpConjugation μ g] with ξ h₁ h₂
  rw [RCLike.inner_apply', RCLike.inner_apply', h₁, h₂, map_mul, Complex.conj_conj]

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (U : E → H ≃ₗᵢ[ℂ] H)
  (hzero : ∀ v, U 0 v = v) (hadd : ∀ x y v, U (x + y) v = U x (U y v))
  (hcont : ∀ f, Continuous fun x => U x f)
  (K : H →SL[starRingEnd ℂ] H)

private theorem symmetric_unitaryCoefficientMeasure
    (hKU : ∀ x v, K (U x v) = U x (K v))
    (hK : ∀ v w, ⟪K v, K w⟫ = conj ⟪v, w⟫) (f : H) (hf : K f = f) :
    MeasurePreserving (fun ξ : E => -ξ)
      (unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure E)
      (unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure E) := by
  let μ : Measure E := unitaryCoefficientMeasure U hzero hadd f (hcont f)
  have : IsFiniteMeasure (μ.map fun ξ => -ξ) := Measure.isFiniteMeasure_map _ _
  refine ⟨measurable_neg, Measure.ext_of_charFun (funext fun x => ?_)⟩
  have he : charFun μ x = ⟪f, U x f⟫ :=
    charFun_unitaryCoefficientMeasure U hzero hadd f (hcont f) x
  rw [show (fun ξ : E => -ξ) = ((-1 : ℝ) • ·) from funext fun ξ => (neg_one_smul ℝ ξ).symm,
    charFun_map_smul, neg_one_smul, charFun_neg, he, ← hK, hf, hKU, hf]

/-- Clause (v): a symbol satisfying the reflection condition preserves real
vectors in its spectral domain. -/
theorem unitarySpectralApply_real
    (hKU : ∀ x v, K (U x v) = U x (K v))
    (hK : ∀ v w, ⟪K v, K w⟫ = conj ⟪v, w⟫)
    (f : H) (hf : K f = f) (m : E → ℂ)
    (hm : MemLp m 2 (unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure E))
    (hSym : ∀ ξ, m (-ξ) = conj (m ξ)) :
    K (unitarySpectralApply U hzero hadd hcont f m hm) =
      unitarySpectralApply U hzero hadd hcont f m hm := by
  let μ : Measure E := unitaryCoefficientMeasure U hzero hadd f (hcont f)
  let J : Lp ℂ 2 μ →ₗᵢ[ℂ] H := unitaryCyclicIsometry U hzero hadd f (hcont f)
  let hneg := symmetric_unitaryCoefficientMeasure U hzero hadd hcont K hKU hK f hf
  let N := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ (fun ξ : E => -ξ) hneg
  let C := shellLpConjugation μ
  have hN (g : Lp ℂ 2 μ) : (N g : E → ℂ) =ᵐ[μ] fun ξ => g (-ξ) :=
    Lp.coeFn_compMeasurePreserving g hneg
  have hCN (g : Lp ℂ 2 μ) : (C (N g) : E → ℂ) =ᵐ[μ] fun ξ => conj (g (-ξ)) :=
    (ae_shellLpConjugation μ (N g)).trans ((hN g).mono fun _ h => congrArg (starRingEnd ℂ) h)
  have hchar (x : E) : C (N (shellCharacterLp μ x)) = shellCharacterLp μ x := by
    apply Lp.ext
    have hcomp := hneg.quasiMeasurePreserving.ae_eq_comp (ae_shellCharacterLp μ x)
    filter_upwards [hCN (shellCharacterLp μ x), hcomp, ae_shellCharacterLp μ x] with ξ h₁ h₂ h₃
    change shellCharacterLp μ x (-ξ) = innerProbChar x (-ξ) at h₂
    rw [h₁, h₂, h₃, innerProbChar_apply, innerProbChar_apply, inner_neg_left,
      ← Complex.exp_conj, map_mul, Complex.ofReal_neg, map_neg, Complex.conj_ofReal, Complex.conj_I,
      neg_mul_neg]
  have hJ (x : E) : J (shellCharacterLp μ x) = U x f :=
    unitaryCyclicIsometry_character U hzero hadd f (hcont f) x
  have he (g : Lp ℂ 2 μ) : K (J g) = J (C (N g)) := by
    apply DenseRange.induction_on (p := fun g => K (J g) = J (C (N g))) (denseRange_shellCharacters μ) g
    · exact isClosed_eq (K.continuous.comp J.continuous)
        (J.continuous.comp (C.continuous.comp N.continuous))
    · intro l
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, map_smulₛₗ,
        hJ, hchar, hKU, hf]
  have hm' : C (N (hm.toLp m)) = hm.toLp m := by
    apply Lp.ext
    have hcomp := hneg.quasiMeasurePreserving.ae_eq_comp hm.coeFn_toLp
    filter_upwards [hCN (hm.toLp m), hcomp, hm.coeFn_toLp] with ξ h₁ h₂ h₃
    change hm.toLp m (-ξ) = m (-ξ) at h₂
    rw [h₁, h₂, h₃, hSym, Complex.conj_conj]
  change K (J (hm.toLp m)) = J (hm.toLp m)
  rw [he, hm']

end SpontaneousStochasticity.TranslationSpectral
