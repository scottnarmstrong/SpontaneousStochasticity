module

public import SpontaneousStochasticity.Deductions.Spectral.Generator
public import SpontaneousStochasticity.TranslationSpectral.Rescaling
public import SpontaneousStochasticity.TranslationSpectral.ShellConsequences
import SpontaneousStochasticity.TranslationSpectral.BoundedEstimates
import SpontaneousStochasticity.TranslationSpectral.Convolution
public import Mathlib.MeasureTheory.Group.Pointwise

/-! # The translation calculus for shells and spatial dilations -/

public section

namespace SpontaneousStochasticity.Deductions.Spectral

open Homogenization MeasureTheory Filter BoundedContinuousFunction TranslationSpectral
open scoped ComplexInnerProductSpace ComplexConjugate Pointwise Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- Lemma 3.3(iii) for a coordinate of the shell translation group. -/
theorem shellSpectralApply_generator (hP : ShellLaw d gamma cstar P)
    (i : Fin d) (f g : Lp ℂ 2 P.toMeasure)
    (hg : Tendsto (fun t : ℝ => t⁻¹ •
      (shellEuclideanTranslation hP (t • EuclideanSpace.single i (1 : ℝ)) f - f))
      (𝓝[≠] 0) (𝓝 g)) :
    ∃ hm : MemLp (fun ξ : EuclideanSpace ℝ (Fin d) => (ξ i : ℂ) * Complex.I)
        2 (shellSpectralMeasure hP f : Measure (EuclideanSpace ℝ (Fin d))),
      g = shellSpectralApply hP f _ hm := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  have he : (fun ξ : EuclideanSpace ℝ (Fin d) => (ξ i : ℂ) * Complex.I) =
      fun ξ => (inner ℝ ξ e : ℂ) * Complex.I := by
    funext ξ
    simp [e, EuclideanSpace.inner_single_right]
  rw [he]
  exact Spectral.unitarySpectralApply_generator (shellEuclideanTranslation hP)
    (shellEuclideanTranslation_zero hP) (shellEuclideanTranslation_add hP)
    (continuous_shellEuclideanTranslation hP) f g e hg

section Rescaling

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : E → H ≃ₗᵢ[ℂ] H)
  (hzero : ∀ v, U 0 v = v) (hadd : ∀ x y v, U (x + y) v = U x (U y v))
  (hcont : ∀ f, Continuous fun x => U x f) (R : ℝ)

local notation "Uᵣ" => rescaledUnitaryAction U R
local notation "hzeroᵣ" => rescaledUnitaryAction_zero U hzero R
local notation "haddᵣ" => rescaledUnitaryAction_add U hadd R
local notation "hcontᵣ" => continuous_rescaledUnitaryAction U hcont R

/-- Lemma 3.3(i). Bounded spectral multipliers of the rescaled action compose
by multiplication of their symbols. -/
theorem rescaledMultiplier_mul (m n : E → ℂ) (hm : Measurable m) (hn : Measurable n)
    {M N : ℝ} (hmB : ∀ ξ, ‖m ξ‖ ≤ M) (hnB : ∀ ξ, ‖n ξ‖ ≤ N) :
    unitaryBoundedMultiplier Uᵣ hzeroᵣ haddᵣ hcontᵣ (fun ξ => m ξ * n ξ) (hm.mul hn)
      (fun ξ => (norm_mul (m ξ) (n ξ)).le.trans
        (mul_le_mul (hmB ξ) (hnB ξ) (norm_nonneg _) ((norm_nonneg _).trans (hmB ξ)))) =
      (unitaryBoundedMultiplier Uᵣ hzeroᵣ haddᵣ hcontᵣ m hm hmB).comp
        (unitaryBoundedMultiplier Uᵣ hzeroᵣ haddᵣ hcontᵣ n hn hnB) :=
  unitaryBoundedMultiplier_mul Uᵣ hzeroᵣ haddᵣ hcontᵣ m hm hmB n hn hnB

/-- Lemma 3.3(i). The norm bound by the supremum of the symbol for the rescaled action. -/
theorem rescaledMultiplier_norm_le (m : E → ℂ) (hm : Measurable m)
    (hb : BddAbove (Set.range fun ξ => ‖m ξ‖)) :
    ‖unitaryBoundedMultiplier Uᵣ hzeroᵣ haddᵣ hcontᵣ m hm
      (M := ⨆ ξ, ‖m ξ‖) (fun ξ => le_ciSup hb ξ)‖ ≤ ⨆ ξ, ‖m ξ‖ :=
  norm_unitaryBoundedMultiplier_le_iSup Uᵣ hzeroᵣ haddᵣ hcontᵣ m hm hb

/-- Lemma 3.3(ii). A symbol with values in the unit interval gives a positive
contraction inequality for the rescaled action. -/
theorem rescaledPositiveContraction (m : E → ℝ) (hm : Measurable m)
    (h₀ : ∀ ξ, 0 ≤ m ξ) (h₁ : ∀ ξ, m ξ ≤ 1) (f : H) :
    let T := unitaryBoundedMultiplier Uᵣ hzeroᵣ haddᵣ hcontᵣ (fun ξ => (m ξ : ℂ))
      (Complex.continuous_ofReal.measurable.comp hm) (M := 1)
      (fun ξ => by rw [Complex.norm_real, Real.norm_of_nonneg (h₀ ξ)]; exact h₁ ξ)
    ‖T f‖ ^ 2 ≤ (⟪f, T f⟫ : ℂ).re :=
  norm_sq_unitaryBoundedMultiplier_le_inner Uᵣ hzeroᵣ haddᵣ hcontᵣ m hm h₀ h₁ f

/-- Lemma 3.3(iii) for the action at spatial scale `R`. -/
theorem rescaledGenerator (f g : H) (e : E)
    (hg : Tendsto (fun t : ℝ => t⁻¹ • (Uᵣ (t • e) f - f)) (𝓝[≠] 0) (𝓝 g)) :
    ∃ hm : MemLp (fun ξ => (inner ℝ ξ e : ℂ) * Complex.I) 2
        (unitaryCoefficientMeasure Uᵣ hzeroᵣ haddᵣ f (hcontᵣ f) : Measure E),
      g = unitarySpectralApply Uᵣ hzeroᵣ haddᵣ hcontᵣ f _ hm :=
  Spectral.unitarySpectralApply_generator Uᵣ hzeroᵣ haddᵣ hcontᵣ f g e hg

/-- Lemma 3.3(iv). Averaging the rescaled translations acts by the positive Fourier transform. -/
theorem rescaledConvolution (f : H) (φ : E → ℂ) (hφ : Integrable φ) :
    ∃ hm : MemLp (fun ξ => ∫ x, φ x * innerProbChar x ξ) 2
        (unitaryCoefficientMeasure Uᵣ hzeroᵣ haddᵣ f (hcontᵣ f) : Measure E),
      unitarySpectralApply Uᵣ hzeroᵣ haddᵣ hcontᵣ f _ hm = ∫ x, φ x • Uᵣ x f :=
  unitarySpectralApply_convolution Uᵣ hzeroᵣ haddᵣ hcontᵣ f φ hφ

/-- The diagonal measure for the rescaled action evaluates a Borel set at its
inverse dilation, as in Lemma 3.3. -/
theorem rescaledCoefficientMeasure (hR : 0 < R) (f : H) (s : Set E) (hs : MeasurableSet s) :
    (unitaryCoefficientMeasure Uᵣ hzeroᵣ haddᵣ f (hcontᵣ f) : Measure E) s =
      (unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure E) (R⁻¹ • s) := by
  have hm : Measurable (fun ξ : E => R • ξ) := (continuous_id.const_smul R).measurable
  rw [unitaryCoefficientMeasure_rescaled U hzero hadd hcont R f,
    Measure.map_apply hm hs, Set.preimage_smul₀ hR.ne' s]

/-- The spectral resolution of the rescaled action is the original resolution
evaluated on the inverse dilation of each Borel set, as in Lemma 3.3. -/
theorem rescaledProjection (hR : 0 < R) (s : Set E) (hs : MeasurableSet s) :
    unitarySpectralProjection Uᵣ hzeroᵣ haddᵣ hcontᵣ s hs =
      unitarySpectralProjection U hzero hadd hcont (R⁻¹ • s)
        (hs.const_smul_of_ne_zero (inv_ne_zero hR.ne')) := by
  rw [unitarySpectralProjection_rescaled U hzero hadd hcont R s hs]
  let A : {s : Set E // MeasurableSet s} :=
    ⟨(fun ξ => R • ξ) ⁻¹' s, (continuous_id.const_smul R).measurable hs⟩
  let B : {s : Set E // MeasurableSet s} :=
    ⟨R⁻¹ • s, hs.const_smul_of_ne_zero (inv_ne_zero hR.ne')⟩
  have hAB : A = B := Subtype.ext (Set.preimage_smul₀ hR.ne' s)
  exact congrArg (fun t => unitarySpectralProjection U hzero hadd hcont t.1 t.2) hAB

end Rescaling

/-- Lemma 3.3(v). Reflection-symmetric symbols preserve real vectors for the
rescaled shell action. -/
theorem rescaledReality (hP : ShellLaw d gamma cstar P) (R : ℝ)
    (f : Lp ℂ 2 P.toMeasure) (hf : shellLpConjugation P.toMeasure f = f)
    (m : EuclideanSpace ℝ (Fin d) → ℂ)
    (hm : MemLp m 2 (unitaryCoefficientMeasure
      (rescaledUnitaryAction (shellEuclideanTranslation hP) R)
      (rescaledUnitaryAction_zero _ (shellEuclideanTranslation_zero hP) R)
      (rescaledUnitaryAction_add _ (shellEuclideanTranslation_add hP) R) f
      (continuous_rescaledUnitaryAction _ (continuous_shellEuclideanTranslation hP) R f) :
      Measure (EuclideanSpace ℝ (Fin d)))) (hSym : ∀ ξ, m (-ξ) = conj (m ξ)) :
    let g := unitarySpectralApply
      (rescaledUnitaryAction (shellEuclideanTranslation hP) R)
      (rescaledUnitaryAction_zero _ (shellEuclideanTranslation_zero hP) R)
      (rescaledUnitaryAction_add _ (shellEuclideanTranslation_add hP) R)
      (continuous_rescaledUnitaryAction _ (continuous_shellEuclideanTranslation hP) R) f m hm
    shellLpConjugation P.toMeasure g = g :=
  unitarySpectralApply_real (rescaledUnitaryAction (shellEuclideanTranslation hP) R)
    (rescaledUnitaryAction_zero _ (shellEuclideanTranslation_zero hP) R)
    (rescaledUnitaryAction_add _ (shellEuclideanTranslation_add hP) R)
    (continuous_rescaledUnitaryAction _ (continuous_shellEuclideanTranslation hP) R)
    (shellLpConjugation P.toMeasure)
    (fun x v => shellLpConjugation_translation hP
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ) (R • x)) v)
    (inner_shellLpConjugation P.toMeasure) f hf m hm hSym

end SpontaneousStochasticity.Deductions.Spectral
