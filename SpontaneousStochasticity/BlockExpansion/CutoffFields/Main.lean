module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Moments
import SpontaneousStochasticity.BlockExpansion.CutoffFields.Defect
import SpontaneousStochasticity.BlockExpansion.CutoffFields.Tiling
import SpontaneousStochasticity.BlockExpansion.CutoffFields.Transport
import SpontaneousStochasticity.Composite.CutoffOwnScale
import SpontaneousStochasticity.Grad.AnnealedIntegrability
import Algsuperdiff.Section4.Provider.GoodEvents.Translate
import Homogenization.Book.Ch02.Theorems.HomogenizationError.AEEq
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Public

/-! # Response, ellipticity and homogenization error of the cutoff coefficient -/

public section

namespace SpontaneousStochasticity.BlockExpansion

open MeasureTheory Homogenization Homogenization.Book.Ch02 Grad CoarseObservables
open Algsuperdiff.Section3

namespace CutoffFields

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem response_of_mean [NeZero d] (hP : ShellLaw d γ cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : Set.Ioi (0 : ℝ)) (r : ℤ) (e : Vec d) (he : vecNormSq e = 1)
    {s B : ℝ} (hs : shellEffectiveConductivity (shellSkewCoeffLaw P ν.1 hκ) = s)
    (hB : shellMeanDefect (shellSkewCoeffLaw P ν.1 hκ) r ≤ B) :
    let μ := shellSkewCoeffLaw P ν.1 hκ
    Integrable (Book.Ch04.restrictionResponseJObservableCubeSet (originCube d r)
      ((Real.sqrt s)⁻¹ • e) (Real.sqrt s • e)) μ ∧
      shellExpectedResponseAt μ r s e ≤ B := by
  constructor
  · have hc := shellSkewCoeffLaw_carrier ν.1 ν.2 hκ
    exact hc.integrable_restrictionResponseJObservableCubeSet_of_integrable_coarseFullBlockMatrixAtCube
        _ _ _ (integrable_shell_coarseBlocks hP hκ ν.1 ν.2 _)
  · rw [← hs, ← shell_meanDefect_eq_expectedResponse hP hκ ν.1 ν.2 r e he]
    exact hB

private theorem centered_ellipticity (hP : ShellLaw d γ cstar P) (ν : Set.Ioi (0 : ℝ))
    (r : ℤ) (z : Vec d) (adj : Bool) (Q : TriadicCube d) (s : ℝ)
    (S : Set.Ioi (0 : ℝ)) {p A : ℝ}
    (h : let M := cutoffABKModel P hP ν
         eLpNorm (fun ω => relativeCoarseEllipticity Q
           (Cutoff.coefficientCutoffTriadicCoeffFamily M r ω) s S)
           (ENNReal.ofReal p) (Cutoff.cutoffSampleLaw M).toMeasure ≤ ENNReal.ofReal A) :
    Moment P p A (fun ω => relativeCoarseEllipticity Q (centeredFamily ν r z adj ω) s S) := by
  refine moment_centered hP ν r z adj (fun a => relativeCoarseEllipticity Q a s S) ?_ h
  intro a b hab
  unfold relativeCoarseEllipticity
  rw [LambdaSq_eq_ofAEEq hab, lambdaSq_eq_ofAEEq hab]

end CutoffFields

open CutoffFields

/-- Lemma 4.7. At the cutoff scale the mean response is of order γ.
On translated cubes the relative ellipticity and homogenization error
satisfy uniform moment bounds in both orientations, with a factor equal
to the number of tiles above the cutoff scale. -/
theorem cutoffFields : cutoffFieldsStmt := by
  intro d cstar hcstar hd
  let : NeZero d := ⟨by omega⟩
  obtain ⟨A, g, hA, hg, hg', hown⟩ := Composite.cutoff_fields_own_scale d cstar hcstar
  obtain ⟨B, g', _, hg₁, herr⟩ := defect_moments d cstar hcstar
  obtain ⟨K, _, hK⟩ := ellipticity_tiling d
  obtain ⟨L, _, hL⟩ := defect_tiling d
  let C := max A (max (K * A) (L * B))
  have hAC : A ≤ C := le_max_left _ _
  have hKC : K * A ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hLC : L * B ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, min g g', hA.trans_le hAC, lt_min hg hg₁,
    (min_le_left _ _).trans (by linarith only [hg']), ?_⟩
  intro γ hγ hsmall P hP r ν z p hp adj a S hκ μ
  have h₀ := hsmall.trans (min_le_left _ _)
  have h₁ := hsmall.trans (min_le_right _ _)
  let M := cutoffABKModel P hP ν
  let σ := (Cutoff.cutoffSampleLaw M).toMeasure
  let Z := fun n s ω => relativeCoarseEllipticity (originCube d n)
    (Cutoff.coefficientCutoffTriadicCoeffFamily M r ω) s S
  have hZ : eLpNorm (Z r (1 / 64)) (ENNReal.ofReal p) σ ≤ ENNReal.ofReal (A * p ^ 4) := by
    have h := (hown γ hγ h₀ P hP r ν false 0 p hp).2.2.2
    simpa only [Bool.false_eq_true, ite_false, Function.comp_apply, id_eq,
      Algsuperdiff.Section4.Provider.GoodEvents.translateCutoffSample_zero] using h
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    obtain ⟨hS, _, hJ, _⟩ := hown γ hγ h₀ P hP r ν adj z p hp
    have hJ' : shellMeanDefect μ r ≤ C * γ :=
      hJ.trans (mul_le_mul_of_nonneg_right hAC hγ.le)
    cases adj
    · exact response_of_mean hP hκ ν r e he hS hJ'
    · exact response_of_mean hP (stationarySkewField_neg hκ) ν r e he hS hJ'
  · exact centered_ellipticity hP ν r z adj _ _ S
      (hZ.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hAC (by positivity))))
  · intro k Q
    constructor
    · apply centered_ellipticity hP ν r z adj Q (1 / 32) S
      refine (hK M r S p (A * p ^ 4) hp hZ k).trans (ENNReal.ofReal_le_ofReal ?_)
      calc
        _ = K * A * 3 ^ (d * k) * p ^ 4 := by ring
        _ ≤ _ := by gcongr
    · refine moment_centered hP ν r z adj
        (fun b => HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) b
          (scalarMatrix S.1)) (fun hab => HomogenizationErrorOnCube_eq_ofAEEq hab _ _ _ _ _) ?_
      have hX := herr γ hγ h₁ P hP r ν p hp
      refine (hL M r p (B * p ^ 2 * Real.sqrt γ) hp hX k).trans (ENNReal.ofReal_le_ofReal ?_)
      calc
        _ = L * B * 3 ^ (d * k) * p ^ 2 * Real.sqrt γ := by ring
        _ ≤ _ := by gcongr

end SpontaneousStochasticity.BlockExpansion
