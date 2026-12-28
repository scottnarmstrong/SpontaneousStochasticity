module

public import SpontaneousStochasticity.Deductions.Nondeg.Real
public import SpontaneousStochasticity.Gaussian.Nondeg.J4.Representation
import SpontaneousStochasticity.Deductions.Nondeg.Projection
import SpontaneousStochasticity.Deductions.Nondeg.Orbits
import SpontaneousStochasticity.Riesz.PhysicalProjectionSymbol
import SpontaneousStochasticity.TranslationSpectral.FourierTranslation
import SpontaneousStochasticity.Gaussian.Nondeg.Fourier.Coordinates
import SpontaneousStochasticity.Gaussian.Stationarity.J1

/-! # White-noise slices diagonalize stationary shifts -/

public section

namespace SpontaneousStochasticity.Deductions.Nondeg

open Homogenization hiding VectorL2 ScalarL2
open MeasureTheory Filter Gaussian TranslationSpectral Riesz EuclideanProjection
open Algsuperdiff.Frozen.Assumptions.ShellField Algsuperdiff.Probability.Stationary
open scoped ENNReal FourierTransform RealInnerProductSpace Topology

noncomputable section

variable {d : ℕ} {psi : Vec d → ℝ} (hpsi : IsShellProfile d psi) (gamma a : ℝ)

private def pull : GaussianSpatialL2 d →L[ℝ] ProjectionComplexL2 d :=
  (Complex.ofRealCLM.compLpL 2 volume).comp
    (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ WithLp.ofLp
      (PiLp.volume_preserving_ofLp (Fin d))).toContinuousLinearMap

private theorem pull_ae (f : GaussianSpatialL2 d) :
    pull f =ᵐ[volume] fun ξ => (f ξ.ofLp : ℂ) := by
  refine (Complex.ofRealCLM.coeFn_compLpL (p := 2)
    (Lp.compMeasurePreserving WithLp.ofLp (PiLp.volume_preserving_ofLp (Fin d)) f)).trans ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving f (PiLp.volume_preserving_ofLp (Fin d))]
    with ξ h
  exact congrArg Complex.ofReal h

private theorem pull_coord (F : SpatialVectorL2 d) (i : Fin d) :
    pull (vectorL2Coord i F) = rieszSpatialCoordinatePullback i F := by
  apply Lp.ext
  filter_upwards [pull_ae (vectorL2Coord i F), (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae_eq_comp
    (j4_ae_vectorCoord i F), ae_rieszSpatialCoordinatePullback i F] with ξ h₁ h₂ h₃
  exact h₁.trans ((congrArg Complex.ofReal h₂).trans h₃.symm)

private theorem commutes (z : Vec d) (f : Lp ℝ 2 (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure)
    (hf : f ∈ firstChaos hpsi gamma a) :
    letI := gaussianChaos_invariant hpsi gamma a
    j4_scalarTransform hpsi gamma a (koopman z f) =
      chaosTranslation z (j4_scalarTransform hpsi gamma a f) := by
  let := gaussianChaos_invariant hpsi gamma a
  rw [j4_scalarTransform_of_mem hpsi gamma a (koopman_firstChaos hpsi gamma a z hf),
    j4_scalarTransform_of_mem hpsi gamma a hf, ← chaosIsometry_koopman]
  exact congrArg (chaosIsometry hpsi gamma a) (Subtype.ext
    (coe_firstChaosKoopman hpsi gamma a z ⟨f, hf⟩).symm)

private def slice (p : Fin d × Fin d) :
    Lp ℝ 2 (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure →L[ℝ] ProjectionComplexL2 d :=
  pull.comp ((j4_noiseSlice p).comp (j4_scalarTransform hpsi gamma a))

private theorem slice_shift (p : Fin d × Fin d) (x : Freq d)
    (f : Lp ℝ 2 (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure)
    (hf : f ∈ firstChaos hpsi gamma a) :
    letI := gaussianChaos_invariant hpsi gamma a
    slice hpsi gamma a p (koopman x.ofLp f) =
      Lp.compMeasurePreserving (fun y => y + -x)
        (measurePreserving_add_right volume (-x)) (slice hpsi gamma a p f) := by
  let := gaussianChaos_invariant hpsi gamma a
  let u := j4_scalarTransform hpsi gamma a f
  let v := j4_noiseSlice p u
  let m := PiLp.volume_preserving_ofLp (Fin d)
  let t := measurePreserving_add_right volume (-x)
  have he : slice hpsi gamma a p (koopman x.ofLp f) = pull (j4_noiseSlice p (chaosTranslation x.ofLp u)) :=
    congrArg (fun w => pull (j4_noiseSlice p w)) (commutes hpsi gamma a x.ofLp f hf)
  rw [he]
  apply Lp.ext
  filter_upwards [pull_ae (j4_noiseSlice p (chaosTranslation x.ofLp u)),
    m.quasiMeasurePreserving.ae_eq_comp (j4_ae_noiseSlice p (chaosTranslation x.ofLp u)),
    m.quasiMeasurePreserving.ae_eq_comp (j4_ae_at_noiseEntry p (ae_chaosTranslation x.ofLp u)),
    Lp.coeFn_compMeasurePreserving (pull v) t,
    t.quasiMeasurePreserving.ae_eq_comp (pull_ae v),
    t.quasiMeasurePreserving.ae_eq_comp
      (m.quasiMeasurePreserving.ae_eq_comp (j4_ae_noiseSlice p u))] with y h₁ h₂ h₃ h₄ h₅ h₆
  exact h₁.trans ((congrArg Complex.ofReal (h₂.trans h₃)).trans
    ((h₄.trans h₅).trans (congrArg Complex.ofReal h₆)).symm)

private def spectrum (p : Fin d × Fin d) :
    Lp ℝ 2 (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure →L[ℝ] ProjectionComplexL2 d :=
  ((Lp.fourierTransformₗᵢ (Freq d) ℂ).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).comp
    (slice hpsi gamma a p)

private theorem spectrum_entry (p : Fin d × Fin d) (i j : Fin d)
    (f : Lp ℝ 2 (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure)
    (hf : f ∈ firstChaos hpsi gamma a) :
    letI := gaussianChaos_invariant hpsi gamma a
    letI := regOrbits (shellLawJ1_gaussianShellLaw hpsi a gamma)
    spectrum hpsi gamma a p (realEntry i j f) =ᵐ[volume] fun ξ =>
      (euclideanGradientSymbol ξ i j : ℂ) * spectrum hpsi gamma a p f ξ := by
  let := gaussianChaos_invariant hpsi gamma a
  let := regOrbits (shellLawJ1_gaussianShellLaw hpsi a gamma)
  apply real_transport i j f _ (-2 * Real.pi) (by nlinarith [Real.pi_pos])
  intro x
  change ⇑(𝓕 (slice hpsi gamma a p (koopman x.ofLp f))) =ᵐ[volume] _
  rw [slice_shift hpsi gamma a p x f hf]
  filter_upwards [ae_fourier_shell_add_right (-x) (slice hpsi gamma a p f)] with ξ h
  refine h.trans ?_
  change (Real.fourierChar ⟪-x, ξ⟫ : ℂ) * (𝓕 (slice hpsi gamma a p f)) ξ =
    BoundedContinuousFunction.innerProbChar x ((-2 * Real.pi) • ξ) * (𝓕 (slice hpsi gamma a p f)) ξ
  rw [Real.fourierChar_apply, BoundedContinuousFunction.innerProbChar_apply,
    real_inner_smul_left, inner_neg_left, real_inner_comm x ξ]
  congr 3
  ring

private theorem spectrum_coord (F : VectorL2 d (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure)
    (p : Fin d × Fin d) (i : Fin d) :
    spectrum hpsi gamma a p (vectorL2Coord i F) =
      𝓕 (rieszSpatialCoordinatePullback i (j4_vectorTransform hpsi gamma a F p)) := by
  rw [← pull_coord, j4_coord_vectorTransform]
  rfl

/-- On every ordered noise slice the stationary spectral matrix acts as
the whole-space Euclidean gradient projection. -/
theorem noise_projection (hd : 2 ≤ d) (F : VectorL2 d (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure)
    (hF : F ∈ j4_vectorChaos hpsi gamma a) (p : Fin d × Fin d) :
    letI := gaussianChaos_invariant hpsi gamma a
    j4_vectorTransform hpsi gamma a (stationaryPotentialProjection F) p =
      euclideanGradientProjection d (j4_vectorTransform hpsi gamma a F p) := by
  let := gaussianChaos_invariant hpsi gamma a
  let := regOrbits (shellLawJ1_gaussianShellLaw hpsi a gamma)
  let V := j4_vectorTransform hpsi gamma a
  have he (i : Fin d) : vectorL2Coord i (stationaryPotentialProjection F) =
      ∑ j, realEntry i j (vectorL2Coord j F) := by
    rw [projection_formula, ← realCoord, map_sum]
    simp_rw [← complexCoord]
    simp only [realEntry_apply]
  have ht (i : Fin d) :
      𝓕 (rieszSpatialCoordinatePullback i (V (stationaryPotentialProjection F) p)) =
      𝓕 (rieszSpatialCoordinatePullback i (euclideanGradientProjection d (V F p))) := by
    rw [show 𝓕 (rieszSpatialCoordinatePullback i (V (stationaryPotentialProjection F) p)) = _
      from (spectrum_coord hpsi gamma a _ p i).symm, he, map_sum]
    apply Lp.ext
    filter_upwards [Lp.coeFn_finsetSum (s := Finset.univ)
      (fun j => spectrum hpsi gamma a p (realEntry i j (vectorL2Coord j F))),
      ae_all_iff.2 (fun j => spectrum_entry hpsi gamma a p i j (vectorL2Coord j F) ((j4_mem_vectorChaos hpsi gamma a).mp hF j)),
      euclideanGradientProjection_physicalFourier hd (V F p)] with ξ h₁ h₂ h₃
    refine h₁.trans (Eq.trans ?_ (h₃ i).symm)
    rw [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [h₂ j, spectrum_coord]
  have hv (i : Fin d) := (Lp.fourierTransformₗᵢ (Freq d) ℂ).injective (ht i)
  apply Lp.ext
  suffices hh : ∀ᵐ ξ ∂(volume : Measure (Freq d)),
      V (stationaryPotentialProjection F) p ξ.ofLp =
        euclideanGradientProjection d (V F p) ξ.ofLp from
    (PiLp.volume_preserving_toLp (Fin d)).quasiMeasurePreserving.ae_eq_comp hh
  filter_upwards [ae_all_iff.2 fun i => ae_rieszSpatialCoordinatePullback i
      (V (stationaryPotentialProjection F) p),
    ae_all_iff.2 fun i => ae_rieszSpatialCoordinatePullback i (euclideanGradientProjection d (V F p))]
    with ξ h₁ h₂
  apply PiLp.ext
  intro i
  exact Complex.ofReal_injective ((h₁ i).symm.trans
    ((congrArg (fun g : ProjectionComplexL2 d => g ξ) (hv i)).trans (h₂ i)))

end

end SpontaneousStochasticity.Deductions.Nondeg
