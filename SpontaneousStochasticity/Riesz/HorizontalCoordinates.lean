module

public import SpontaneousStochasticity.Riesz.RealCoordinates
public import SpontaneousStochasticity.TranslationSpectral.ShellResolution
public import Algsuperdiff.Probability.StationaryProjection
import SpontaneousStochasticity.Shell.Actions

/-! # Horizontal gradients in real and complex coordinates -/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory Homogenization TranslationSpectral Algsuperdiff.Frozen.Assumptions
  Algsuperdiff.Probability.Stationary
open scoped ENNReal

noncomputable section

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The stationary translation action underlying the shell Koopman representation. -/
scoped instance shellSequenceAddAction : AddAction (Vec d) (ShellSequence d) where
  vadd := ShellField.translateSequence
  zero_vadd ω := by
    funext j
    exact ShellField.translate_zero (ω j)
  add_vadd x y ω := by
    funext j
    apply ShellField.ext
    intro z
    change ω j (z + (x + y)) = ω j ((z + x) + y)
    rw [add_assoc]

scoped instance shellSequenceMeasurableConstVAdd : MeasurableConstVAdd (Vec d) (ShellSequence d) :=
  ⟨ShellField.measurable_translateSequence⟩

/-- The probability law of the samples is invariant under the sequence action. -/
theorem shellSequence_vaddInvariant (hP : ShellLaw d gamma cstar P) :
    VAddInvariantMeasure (Vec d) (ShellSequence d) P.toMeasure :=
  ⟨fun x _s hs => (Shell.measurePreserving_translate hP x).measure_preimage hs.nullMeasurableSet⟩

private theorem ae_rieszKoopman {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [hp : VAddInvariantMeasure (Vec d) (ShellSequence d) P.toMeasure] (x : Vec d)
    (f : Lp E 2 P.toMeasure) :
    (koopman (μ := P.toMeasure) x f : ShellSequence d → E) =ᵐ[P.toMeasure]
      f ∘ ShellField.translateSequence x :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_const_vadd x)

private theorem rieszKoopman_compLpL {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [hp : VAddInvariantMeasure (Vec d) (ShellSequence d) P.toMeasure] (x : Vec d)
    (L : E →L[ℝ] F) (f : Lp E 2 P.toMeasure) :
    L.compLpL 2 P.toMeasure (koopman x f) = koopman x (L.compLpL 2 P.toMeasure f) := by
  let hx := (measurePreserving_const_vadd (μ := P.toMeasure) x).quasiMeasurePreserving
  apply Lp.ext
  filter_upwards [L.coeFn_compLpL (koopman x f), ae_rieszKoopman x f,
    ae_rieszKoopman x (L.compLpL 2 P.toMeasure f),
    hx.ae_eq_comp (L.coeFn_compLpL f)] with ω h₁ h₂ h₃ h₄
  rw [h₁, h₃]
  exact (congrArg L h₂).trans h₄.symm

private theorem rieszKoopman_complex (hP : ShellLaw d gamma cstar P)
    [VAddInvariantMeasure (Vec d) (ShellSequence d) P.toMeasure] (x : Vec d)
    (f : Lp ℂ 2 P.toMeasure) :
    koopman x f = shellTranslation hP x f :=
  Lp.ext ((ae_rieszKoopman x f).trans (ae_shellTranslation hP x f).symm)

private theorem shellEuclideanTranslation_single (hP : ShellLaw d gamma cstar P) (i : Fin d)
    (t : ℝ) (f : Lp ℂ 2 P.toMeasure) :
    shellEuclideanTranslation hP (t • EuclideanSpace.single i (1 : ℝ)) f =
      shellTranslation hP (t • (Pi.single i (1 : ℝ) : Vec d)) f :=
  rfl

/-- Complexifying each real coordinate of a horizontal derivative gives the
strong derivative of the complex orbit. -/
theorem hasDerivAt_rieszComplexCoordinate (hP : ShellLaw d gamma cstar P)
    [VAddInvariantMeasure (Vec d) (ShellSequence d) P.toMeasure]
    {g : ScalarL2 P.toMeasure} {F : VectorL2 d P.toMeasure}
    (hF : HasHorizontalGradient g F) (i : Fin d) :
    HasDerivAt (fun t : ℝ =>
      shellEuclideanTranslation hP (t • EuclideanSpace.single i (1 : ℝ))
        (Complex.ofRealCLM.compLpL 2 P.toMeasure g)) (rieszComplexCoordinate i F) 0 := by
  have he : Complex.ofRealCLM.compLpL 2 P.toMeasure (vectorL2Coord i F) =
      rieszComplexCoordinate i F := by
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL (vectorL2Coord i F),
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).coeFn_compLpL F,
      ae_rieszComplexCoordinate i F] with ω h₁ h₂ h₃
    exact h₁.trans ((congrArg Complex.ofRealCLM h₂).trans h₃.symm)
  have h := (Complex.ofRealCLM.compLpL 2 P.toMeasure).hasFDerivAt.comp_hasDerivAt 0 (hF i)
  rw [he] at h
  convert h using 1
  funext t
  exact (shellEuclideanTranslation_single hP i t _).trans
    ((rieszKoopman_complex hP _ _).symm.trans (rieszKoopman_compLpL _ _ _).symm)

/-- Taking real parts of complex coordinate derivatives preserves the full
strong horizontal gradient. -/
theorem hasHorizontalGradient_rieszRealVector (hP : ShellLaw d gamma cstar P)
    [VAddInvariantMeasure (Vec d) (ShellSequence d) P.toMeasure]
    {g : Lp ℂ 2 P.toMeasure} {v : Fin d → Lp ℂ 2 P.toMeasure}
    (hv : ∀ i, HasDerivAt (fun t : ℝ =>
      shellEuclideanTranslation hP (t • EuclideanSpace.single i (1 : ℝ)) g) (v i) 0) :
    HasHorizontalGradient (Complex.reCLM.compLpL 2 P.toMeasure g) (rieszRealVector v) := by
  intro i
  have he : Complex.reCLM.compLpL 2 P.toMeasure (v i) =
      vectorL2Coord i (rieszRealVector v) := by
    apply Lp.ext
    filter_upwards [Complex.reCLM.coeFn_compLpL (v i), ae_rieszRealVector v,
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).coeFn_compLpL (rieszRealVector v)]
      with ω h₁ h₂ h₃
    exact h₁.trans (h₃.trans (congrArg (fun x : HilbertVec d => x i) h₂)).symm
  have h := (Complex.reCLM.compLpL 2 P.toMeasure).hasFDerivAt.comp_hasDerivAt 0 (hv i)
  rw [he] at h
  convert h using 1
  funext t
  exact (rieszKoopman_compLpL _ _ _).symm.trans (congrArg (Complex.reCLM.compLpL 2 P.toMeasure)
    ((rieszKoopman_complex hP _ _).trans (shellEuclideanTranslation_single hP i t _).symm))

end

end SpontaneousStochasticity.Riesz
