module

public import SpontaneousStochasticity.Gaussian.Nondeg.Chaos.Translation
public import SpontaneousStochasticity.EuclideanProjection.Exhaustion
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stationary and spatial coordinates for the Gaussian projection

The vector coordinate maps and the slices at ordered matrix entries decompose
the real Hilbert inner products used in the projection argument.
-/

public section

namespace SpontaneousStochasticity.Gaussian

open Homogenization MeasureTheory Algsuperdiff.Probability.Stationary
open scoped InnerProductSpace ENNReal

noncomputable section

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem j4_ae_vectorCoord (i : Fin d) (F : VectorL2 d μ) :
    vectorL2Coord i F =ᵐ[μ] fun x => F x i :=
  (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin d => ℝ) i).coeFn_compLpL F

theorem j4_vector_ext {F G : VectorL2 d μ}
    (h : ∀ i, vectorL2Coord i F = vectorL2Coord i G) : F = G := by
  apply Lp.ext
  have he (i : Fin d) : ∀ᵐ x ∂μ, F x i = G x i :=
    (j4_ae_vectorCoord i F).symm.trans ((h i) ▸ j4_ae_vectorCoord i G)
  filter_upwards [ae_all_iff.2 he] with x hx
  exact PiLp.ext hx

theorem j4_inner_vector (F G : VectorL2 d μ) :
    ⟪F, G⟫_ℝ = ∑ i, ⟪vectorL2Coord i F, vectorL2Coord i G⟫_ℝ := by
  let f := fun (i : Fin d) (x : Ω) =>
    ⟪vectorL2Coord i F x, vectorL2Coord i G x⟫_ℝ
  have hf (i : Fin d) : Integrable (f i) μ := L2.integrable_inner _ _
  simp only [L2.inner_def]
  rw [← integral_finsetSum Finset.univ (fun i _ => hf i)]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.2 (fun i => j4_ae_vectorCoord i F),
    ae_all_iff.2 (fun i => j4_ae_vectorCoord i G)] with x hx hy
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by simp only [f, hx i, hy i]

private def j4_coordinateLine (i : Fin d) : ℝ →L[ℝ] HilbertVec d :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (PiLp.single 2 i 1)

private theorem j4_coordinateLine_apply (i j : Fin d) (r : ℝ) :
    j4_coordinateLine i r j = if i = j then r else 0 := by
  change (r • PiLp.single 2 i 1 : HilbertVec d) j = _
  rw [PiLp.smul_apply, PiLp.single_apply]
  by_cases h : i = j
  · subst j
    simp
  · simp [h, Ne.symm h]

/-- Assemble a vector-valued L² function from its scalar coordinates. -/
def j4_vectorOfCoords (f : Fin d → ScalarL2 μ) : VectorL2 d μ :=
  ∑ i, (j4_coordinateLine i).compLpL 2 μ (f i)

theorem j4_coord_vectorOfCoords (f : Fin d → ScalarL2 μ) (j : Fin d) :
    vectorL2Coord j (j4_vectorOfCoords f) = f j := by
  classical
  have h (i : Fin d) :
      vectorL2Coord j ((j4_coordinateLine i).compLpL 2 μ (f i)) =
        if i = j then f i else 0 := by
    apply Lp.ext
    filter_upwards [j4_ae_vectorCoord j ((j4_coordinateLine i).compLpL 2 μ (f i)),
      (j4_coordinateLine i).coeFn_compLpL (f i), Lp.coeFn_zero ℝ 2 μ] with x hx hy hz
    rw [hx, hy, j4_coordinateLine_apply]
    split
    · rfl
    · exact hz.symm
  rw [j4_vectorOfCoords, map_sum]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private abbrev j4_noiseMeasure (d : ℕ) : Measure ((Fin d × Fin d) × Vec d) :=
  (Measure.count : Measure (Fin d × Fin d)).prod volume

private theorem j4_sliceMeasure_le (p : Fin d × Fin d) :
    Measure.map (Prod.mk p) (volume : Measure (Vec d)) ≤ (1 : ℝ≥0∞) • j4_noiseMeasure d := by
  rw [one_smul, ← Measure.dirac_prod]
  exact Measure.prod_mono (Measure.le_sum (fun q => Measure.dirac q) p) le_rfl

private theorem j4_sliceMeasurePreserving (p : Fin d × Fin d) :
    MeasurePreserving (Prod.mk p) (volume : Measure (Vec d))
      (Measure.map (Prod.mk p) volume) :=
  ⟨measurable_prodMk_left, rfl⟩

/-- Restrict a spatial noise test to one ordered matrix entry. -/
def j4_noiseSlice (p : Fin d × Fin d) :
    GaussianNoiseSpatialL2 d →L[ℝ] GaussianSpatialL2 d :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ (j4_sliceMeasurePreserving p)).toContinuousLinearMap.comp
    (Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top (j4_sliceMeasure_le p))

theorem j4_ae_noiseSlice (p : Fin d × Fin d) (F : GaussianNoiseSpatialL2 d) :
    j4_noiseSlice p F =ᵐ[volume] fun x => F (p, x) := by
  let A : GaussianNoiseSpatialL2 d →L[ℝ] Lp ℝ 2 (Measure.map (Prod.mk p) volume) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top (j4_sliceMeasure_le p)
  exact (Lp.coeFn_compMeasurePreserving (A F) (j4_sliceMeasurePreserving p)).trans
    ((j4_sliceMeasurePreserving p).quasiMeasurePreserving.ae
      (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top (j4_sliceMeasure_le p) F))

theorem j4_ae_at_noiseEntry (p : Fin d × Fin d)
    {f g : (Fin d × Fin d) × Vec d → ℝ} (h : f =ᵐ[(Measure.count : Measure (Fin d × Fin d)).prod volume] g) :
    (fun x => f (p, x)) =ᵐ[volume] fun x => g (p, x) := by
  have hle : Measure.map (Prod.mk p) (volume : Measure (Vec d)) ≤ j4_noiseMeasure d := by
    simpa only [one_smul] using j4_sliceMeasure_le p
  exact (j4_sliceMeasurePreserving p).quasiMeasurePreserving.ae (hle.absolutelyContinuous.ae_eq h)

theorem j4_inner_noiseSlices (F G : GaussianNoiseSpatialL2 d) :
    ⟪F, G⟫_ℝ = ∑ p, ⟪j4_noiseSlice p F, j4_noiseSlice p G⟫_ℝ := by
  rw [L2.inner_def, integral_prod _ (L2.integrable_inner F G), integral_count]
  apply Finset.sum_congr rfl
  intro p _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [j4_ae_noiseSlice p F, j4_ae_noiseSlice p G] with x hf hg
  rw [hf, hg]

end

end SpontaneousStochasticity.Gaussian
