module

public import SpontaneousStochasticity.Gaussian.Nondeg.J4.Coordinates
public import SpontaneousStochasticity.Gaussian.Nondeg.Chaos.Koopman
import SpontaneousStochasticity.EuclideanProjection.Exhaustion
import SpontaneousStochasticity.Gaussian.Nondeg.Fourier.Coordinates
import SpontaneousStochasticity.TranslationSpectral.FourierTranslation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Calculus.Deriv.Slope
import Algsuperdiff.Section3.Provider.Corrector.MollifiedDecorrelation

/-!
# Vector first chaos in spatial coordinates

The scalar chaos isometry, applied to each vector coordinate, represents the
stationary vector first chaos as a closed subspace of a finite Hilbert sum of
spatial vector fields.
-/

public section

namespace SpontaneousStochasticity.Gaussian

open Homogenization hiding VectorL2 ScalarL2
open MeasureTheory Filter
open Algsuperdiff.Frozen.Assumptions.ShellField Algsuperdiff.Probability.Stationary
open EuclideanProjection
open scoped InnerProductSpace Topology

noncomputable section

variable {d : ℕ} {psi : Vec d → ℝ} (hpsi : IsShellProfile d psi) (gamma a : ℝ)

/-- Vector fields whose scalar coordinates are in the first chaos. -/
def j4_vectorChaos : Submodule ℝ (VectorL2 d (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure) :=
  ⨅ i : Fin d, (firstChaos hpsi gamma a).comap (vectorL2Coord (μ := (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure) i).toLinearMap

theorem j4_mem_vectorChaos {F : VectorL2 d (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure} :
    F ∈ j4_vectorChaos hpsi gamma a ↔ ∀ i, vectorL2Coord i F ∈ firstChaos hpsi gamma a := by
  rw [j4_vectorChaos, Submodule.mem_iInf]
  rfl

theorem j4_isClosed_vectorChaos :
    IsClosed (j4_vectorChaos hpsi gamma a : Set (VectorL2 d (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure)) := by
  have he : (j4_vectorChaos hpsi gamma a : Set (VectorL2 d (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure)) =
      ⋂ i : Fin d, vectorL2Coord i ⁻¹' (firstChaos hpsi gamma a : Set (Lp ℝ 2 (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure)) := by
    ext F
    rw [Set.mem_iInter]
    exact j4_mem_vectorChaos hpsi gamma a
  rw [he]
  exact isClosed_iInter fun i =>
    (isClosed_firstChaos hpsi gamma a).preimage (vectorL2Coord i).continuous

/-- First-chaos noise representation after projecting a scalar onto the chaos. -/
def j4_scalarTransform : Lp ℝ 2 (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure →L[ℝ] GaussianNoiseSpatialL2 d :=
  (chaosIsometry hpsi gamma a).toContinuousLinearMap.comp
    (firstChaos hpsi gamma a).orthogonalProjectionOnto

theorem j4_scalarTransform_of_mem {f : Lp ℝ 2 (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure} (hf : f ∈ firstChaos hpsi gamma a) :
    j4_scalarTransform hpsi gamma a f = chaosIsometry hpsi gamma a ⟨f, hf⟩ := by
  change chaosIsometry hpsi gamma a ((firstChaos hpsi gamma a).orthogonalProjectionOnto f) = _
  rw [(firstChaos hpsi gamma a).orthogonalProjectionOnto_mem_subspace_eq_self ⟨f, hf⟩]

/-- At each ordered noise entry, the first-chaos image is a spatial vector field. -/
abbrev J4SpatialSum (d : ℕ) := PiLp 2 (fun _ : Fin d × Fin d => SpatialVectorL2 d)

private def j4_spatialEntry (p : Fin d × Fin d) (F : VectorL2 d (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure) : SpatialVectorL2 d :=
  j4_vectorOfCoords fun i => j4_noiseSlice p
    (j4_scalarTransform hpsi gamma a (vectorL2Coord i F))

private theorem j4_spatialEntry_add (p : Fin d × Fin d) (F G : VectorL2 d (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure) :
    j4_spatialEntry hpsi gamma a p (F + G) =
      j4_spatialEntry hpsi gamma a p F + j4_spatialEntry hpsi gamma a p G := by
  apply j4_vector_ext
  intro i
  simp only [j4_spatialEntry, j4_coord_vectorOfCoords, map_add]

private theorem j4_spatialEntry_smul (p : Fin d × Fin d) (c : ℝ) (F : VectorL2 d (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure) :
    j4_spatialEntry hpsi gamma a p (c • F) = c • j4_spatialEntry hpsi gamma a p F := by
  apply j4_vector_ext
  intro i
  simp only [j4_spatialEntry, j4_coord_vectorOfCoords, map_smul]

/-- The spatial representation of the coordinatewise first-chaos projection. -/
def j4_vectorTransform : VectorL2 d (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure →ₗ[ℝ] J4SpatialSum d where
  toFun F := WithLp.toLp 2 (fun p => j4_spatialEntry hpsi gamma a p F)
  map_add' F G := PiLp.ext (j4_spatialEntry_add hpsi gamma a · F G)
  map_smul' c F := PiLp.ext (j4_spatialEntry_smul hpsi gamma a · c F)

theorem j4_coord_vectorTransform (F : VectorL2 d (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure) (p : Fin d × Fin d) (i : Fin d) :
    vectorL2Coord i (j4_vectorTransform hpsi gamma a F p) =
      j4_noiseSlice p (j4_scalarTransform hpsi gamma a (vectorL2Coord i F)) :=
  j4_coord_vectorOfCoords _ _

theorem j4_inner_vectorTransform (F G : VectorL2 d (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure) (hF : F ∈ j4_vectorChaos hpsi gamma a) :
    ⟪j4_vectorTransform hpsi gamma a F, j4_vectorTransform hpsi gamma a G⟫_ℝ = ⟪F, G⟫_ℝ := by
  rw [PiLp.inner_apply, j4_inner_vector]
  simp_rw [j4_inner_vector (μ := (volume : Measure (Vec d))), j4_coord_vectorTransform]
  rw [Finset.sum_comm]
  simp_rw [← j4_inner_noiseSlices]
  refine Finset.sum_congr rfl fun i _ => ?_
  let S := firstChaos hpsi gamma a
  let f : S := ⟨vectorL2Coord i F, (j4_mem_vectorChaos hpsi gamma a).1 hF i⟩
  let g := vectorL2Coord i G
  change ⟪j4_scalarTransform hpsi gamma a (f : Lp ℝ 2 (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure),
    chaosIsometry hpsi gamma a (S.orthogonalProjectionOnto g)⟫_ℝ = ⟪(f : Lp ℝ 2 (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure), g⟫_ℝ
  rw [j4_scalarTransform_of_mem hpsi gamma a f.2, LinearIsometry.inner_map_map]
  exact S.inner_orthogonalProjectionOnto_eq_of_mem_left _ _

/-- The spatial representation is isometric on the vector first chaos. -/
@[expose] def j4_vectorChaosIsometry : j4_vectorChaos hpsi gamma a →ₗᵢ[ℝ] J4SpatialSum d where
  toLinearMap := (j4_vectorTransform hpsi gamma a).comp (j4_vectorChaos hpsi gamma a).subtype
  norm_map' F := by
    change ‖j4_vectorTransform hpsi gamma a F.1‖ = ‖F.1‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      j4_inner_vectorTransform hpsi gamma a _ _ F.2]

theorem j4_vectorChaosIsometry_apply (F : j4_vectorChaos hpsi gamma a) :
    j4_vectorChaosIsometry hpsi gamma a F = j4_vectorTransform hpsi gamma a F.1 := rfl

private theorem j4_scalarTransform_koopman (z : Vec d) (f : Lp ℝ 2 (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure) :
    letI := gaussianChaos_invariant hpsi gamma a
    j4_scalarTransform hpsi gamma a (koopman z f) =
      chaosTranslation z (j4_scalarTransform hpsi gamma a f) := by
  let := gaussianChaos_invariant hpsi gamma a
  let S := firstChaos hpsi gamma a
  let f₀ := S.orthogonalProjectionOnto f
  change chaosIsometry hpsi gamma a (S.orthogonalProjectionOnto (koopman z f)) =
    chaosTranslation z (chaosIsometry hpsi gamma a f₀)
  rw [← chaosIsometry_koopman]
  congr 1
  apply Subtype.ext
  rw [← S.starProjection_apply, coe_firstChaosKoopman, starProjection_firstChaos_koopman_comm]
  rfl

private theorem j4_noiseSlice_translation (p : Fin d × Fin d) (z : Vec d)
    (u : GaussianNoiseSpatialL2 d) :
    j4_noiseSlice p (chaosTranslation z u) =
      Lp.compMeasurePreserving (fun x => x + (-z))
        (measurePreserving_add_right volume (-z)) (j4_noiseSlice p u) := by
  apply Lp.ext
  have hp := measurePreserving_add_right (volume : Measure (Vec d)) (-z)
  filter_upwards [j4_ae_noiseSlice p (chaosTranslation z u),
    j4_ae_at_noiseEntry p (ae_chaosTranslation z u),
    Lp.coeFn_compMeasurePreserving (j4_noiseSlice p u) hp,
    hp.quasiMeasurePreserving.ae (j4_ae_noiseSlice p u)] with x h₁ h₂ h₃ h₄
  have h₄' : j4_noiseSlice p u (x + -z) = u (p, x + -z) := h₄
  rw [h₁, h₂, h₃, Function.comp_apply, h₄', sub_eq_add_neg]

end

end SpontaneousStochasticity.Gaussian
