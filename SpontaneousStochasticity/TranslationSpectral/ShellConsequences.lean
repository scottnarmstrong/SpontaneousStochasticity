module

public import SpontaneousStochasticity.TranslationSpectral.ShellResolution
public import SpontaneousStochasticity.TranslationSpectral.Reality
import SpontaneousStochasticity.TranslationSpectral.ShellErgodic
import SpontaneousStochasticity.TranslationSpectral.ZeroProjection
import SpontaneousStochasticity.Deductions.Spectral.Generator
import SpontaneousStochasticity.TranslationSpectral.Convolution

/-! # Real shell vectors and the zero-frequency mean -/

public section

namespace SpontaneousStochasticity.TranslationSpectral

open Homogenization MeasureTheory Filter BoundedContinuousFunction
open scoped ComplexInnerProductSpace ComplexConjugate Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- Pointwise complex conjugation commutes with the shell translations. -/
theorem shellLpConjugation_translation (hP : ShellLaw d gamma cstar P)
    (x : Vec d) (f : Lp ℂ 2 P.toMeasure) :
    shellLpConjugation P.toMeasure (shellTranslation hP x f) =
      shellTranslation hP x (shellLpConjugation P.toMeasure f) := by
  apply Lp.ext
  filter_upwards [ae_shellLpConjugation P.toMeasure (shellTranslation hP x f),
    ae_shellTranslation hP x f,
    ae_shellTranslation hP x (shellLpConjugation P.toMeasure f),
    (Shell.measurePreserving_translate hP x).quasiMeasurePreserving.ae_eq_comp
      (ae_shellLpConjugation P.toMeasure f)] with j h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  rfl

/-- The Borel calculus of the shell translations on its scalar spectral domain. -/
@[expose] noncomputable def shellSpectralApply (hP : ShellLaw d gamma cstar P)
    (f : Lp ℂ 2 P.toMeasure) (m : EuclideanSpace ℝ (Fin d) → ℂ)
    (hm : MemLp m 2 (shellSpectralMeasure hP f : Measure (EuclideanSpace ℝ (Fin d)))) :
    Lp ℂ 2 P.toMeasure :=
  unitarySpectralApply (shellEuclideanTranslation hP) (shellEuclideanTranslation_zero hP)
    (shellEuclideanTranslation_add hP) (continuous_shellEuclideanTranslation hP) f m hm

/-- A convergent coordinate difference quotient has spectral symbol `i ξⱼ`. -/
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
  exact Deductions.Spectral.unitarySpectralApply_generator (shellEuclideanTranslation hP)
    (shellEuclideanTranslation_zero hP) (shellEuclideanTranslation_add hP)
    (continuous_shellEuclideanTranslation hP) f g e hg

/-- Lemma 3.3(iv): the Fourier transform of an integrable kernel acts as an average over
translations. -/
theorem shellSpectralApply_convolution (hP : ShellLaw d gamma cstar P)
    (f : Lp ℂ 2 P.toMeasure) (φ : EuclideanSpace ℝ (Fin d) → ℂ) (hφ : Integrable φ) :
    ∃ hm : MemLp (fun ξ => ∫ x, φ x * innerProbChar x ξ) 2
        (shellSpectralMeasure hP f : Measure (EuclideanSpace ℝ (Fin d))),
      shellSpectralApply hP f _ hm = ∫ x, φ x • shellEuclideanTranslation hP x f :=
  unitarySpectralApply_convolution (shellEuclideanTranslation hP) (shellEuclideanTranslation_zero hP)
    (shellEuclideanTranslation_add hP) (continuous_shellEuclideanTranslation hP) f φ hφ

/-- Reflection-symmetric symbols preserve real shell functions in their domain. -/
theorem shellSpectralApply_real (hP : ShellLaw d gamma cstar P)
    (f : Lp ℂ 2 P.toMeasure) (hf : shellLpConjugation P.toMeasure f = f)
    (m : EuclideanSpace ℝ (Fin d) → ℂ)
    (hm : MemLp m 2 (shellSpectralMeasure hP f : Measure (EuclideanSpace ℝ (Fin d))))
    (hSym : ∀ ξ, m (-ξ) = conj (m ξ)) :
    shellLpConjugation P.toMeasure (shellSpectralApply hP f m hm) =
      shellSpectralApply hP f m hm :=
  unitarySpectralApply_real (shellEuclideanTranslation hP) (shellEuclideanTranslation_zero hP)
    (shellEuclideanTranslation_add hP) (continuous_shellEuclideanTranslation hP)
    (shellLpConjugation P.toMeasure)
    (fun x g => shellLpConjugation_translation hP
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ) x) g)
    (inner_shellLpConjugation P.toMeasure) f hf m hm hSym

private theorem shell_const_fixed (hP : ShellLaw d gamma cstar P) (x : Vec d) (c : ℂ) :
    shellTranslation hP x (Lp.const 2 P.toMeasure c) = Lp.const 2 P.toMeasure c := by
  apply Lp.ext
  exact (ae_shellTranslation hP x (Lp.const 2 P.toMeasure c)).trans
    (((Shell.measurePreserving_translate hP x).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_const (p := 2) (μ := P.toMeasure) (c := c))).trans
      (Lp.coeFn_const (p := 2) (μ := P.toMeasure) (c := c)).symm)

/-- In the joint shell spectrum the atom at zero is exactly the projection onto
constants, with its value given by expectation under the shell probability. -/
theorem shellSpectralProjection_zero_eq_mean (hP : ShellLaw d gamma cstar P)
    (f : Lp ℂ 2 P.toMeasure) :
    shellSpectralProjection hP {(0 : EuclideanSpace ℝ (Fin d))} (measurableSet_singleton _) f =
      Lp.const 2 P.toMeasure (∫ j, f j ∂P.toMeasure) := by
  let Q := unitarySpectralProjection (shellEuclideanTranslation hP) (shellEuclideanTranslation_zero hP)
    (shellEuclideanTranslation_add hP) (continuous_shellEuclideanTranslation hP)
    {(0 : EuclideanSpace ℝ (Fin d))} (measurableSet_singleton _)
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  have hfixed (x : Vec d) : shellTranslation hP x (Q f) = Q f := by
    have h := unitarySpectralProjection_zero_fixed (shellEuclideanTranslation hP)
      (shellEuclideanTranslation_zero hP) (shellEuclideanTranslation_add hP)
      (continuous_shellEuclideanTranslation hP) f (e.symm x)
    change shellTranslation hP (e (e.symm x)) (Q f) = Q f at h
    rwa [ContinuousLinearEquiv.apply_symm_apply] at h
  let v : Lp ℂ 2 P.toMeasure := Lp.const 2 P.toMeasure 1
  have hv : Q v = v :=
    unitarySpectralProjection_zero_of_fixed (shellEuclideanTranslation hP)
      (shellEuclideanTranslation_zero hP) (shellEuclideanTranslation_add hP)
      (continuous_shellEuclideanTranslation hP) v (fun _ => shell_const_fixed hP _ _)
  have hsym : (Q : Lp ℂ 2 P.toMeasure →ₗ[ℂ] Lp ℂ 2 P.toMeasure).IsSymmetric :=
    unitarySpectralProjection_isSymmetric (shellEuclideanTranslation hP)
      (shellEuclideanTranslation_zero hP) (shellEuclideanTranslation_add hP)
      (continuous_shellEuclideanTranslation hP) _ _
  have hi : ⟪v, Q f⟫ = ⟪v, f⟫ := by
    change ⟪v, (Q : Lp ℂ 2 P.toMeasure →ₗ[ℂ] Lp ℂ 2 P.toMeasure) f⟫ = _
    rw [← hsym v f]
    change ⟪Q v, f⟫ = _
    rw [hv]
  have hmean : (∫ j, Q f j ∂P.toMeasure) = ∫ j, f j ∂P.toMeasure := by
    simpa only [v, inner_shellLp_const, map_one, one_mul] using hi
  unfold shellSpectralProjection
  change Q f = _
  rw [shellTranslation_eq_mean_of_fixed hP (Q f) hfixed, hmean]

end SpontaneousStochasticity.TranslationSpectral
