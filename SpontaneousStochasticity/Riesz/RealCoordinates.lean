module

public import Homogenization.Ambient.HilbertFinite
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Real vector L² and complex scalar coordinates

The real-part map reconstructs vectors in the Hilbert carrier, with an
inner-product identity relating it to the complex coordinate embedding.
-/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory Homogenization
open scoped ENNReal ComplexConjugate

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Complex embedding of a real vector's coordinate as a continuous map of L² spaces. -/
noncomputable def rieszComplexCoordinate (i : Fin d) : Lp (HilbertVec d) 2 μ →L[ℝ] Lp ℂ 2 μ :=
  (Complex.ofRealCLM.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i)).compLpL 2 μ

theorem ae_rieszComplexCoordinate (i : Fin d) (F : Lp (HilbertVec d) 2 μ) :
    (rieszComplexCoordinate i F : Ω → ℂ) =ᵐ[μ] fun ω => (F ω i : ℂ) :=
  ContinuousLinearMap.coeFn_compLpL _ F

private noncomputable def coordinateInsert (i : Fin d) : ℂ →L[ℝ] HilbertVec d :=
  Complex.reCLM.smulRight (EuclideanSpace.single i (1 : ℝ))

private theorem coordinateInsert_apply (i k : Fin d) (z : ℂ) :
    coordinateInsert i z k = if k = i then z.re else 0 := by
  classical
  by_cases h : k = i
  · subst k
    simp [coordinateInsert]
  · simp [coordinateInsert, h]

/-- Assemble the real parts of complex scalar L² coordinates into a real vector. -/
noncomputable def rieszRealVector : (Fin d → Lp ℂ 2 μ) →L[ℝ] Lp (HilbertVec d) 2 μ :=
  ∑ i : Fin d, ((coordinateInsert i).compLpL 2 μ).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => Lp ℂ 2 μ) i)

/-- The assembled vector is represented by the real parts on a common event. -/
theorem ae_rieszRealVector (v : Fin d → Lp ℂ 2 μ) :
    (rieszRealVector v : Ω → HilbertVec d) =ᵐ[μ]
      fun ω => HilbertVec.ofVec (fun i => (v i ω).re) := by
  classical
  let V (i : Fin d) := (coordinateInsert i).compLpL 2 μ (v i)
  have he : rieszRealVector v = ∑ i : Fin d, V i := by
    simp only [rieszRealVector, _root_.sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, V]
  rw [he]
  filter_upwards [Lp.coeFn_finsetSum (s := Finset.univ) V,
    ae_all_iff.2 (fun i => (coordinateInsert i).coeFn_compLpL (v i))] with ω hsum hi
  apply PiLp.ext
  intro k
  rw [hsum, Finset.sum_apply]
  change (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) k)
    (∑ i : Fin d, V i ω) = (v k ω).re
  rw [map_sum]
  simp only [PiLp.proj_apply, V, hi, coordinateInsert_apply, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

theorem rieszRealVector_complexCoordinate (F : Lp (HilbertVec d) 2 μ) :
    rieszRealVector (fun i => rieszComplexCoordinate i F) = F := by
  apply Lp.ext
  filter_upwards [ae_rieszRealVector (fun i => rieszComplexCoordinate i F),
    ae_all_iff.2 (fun i => ae_rieszComplexCoordinate i F)] with ω h₁ h₂
  rw [h₁]
  apply PiLp.ext
  intro i
  change (rieszComplexCoordinate i F ω).re = F ω i
  rw [h₂, Complex.ofReal_re]

/-- The real pairing with the reconstructed vector is the real part of the
sum of complex coordinate pairings. -/
theorem inner_rieszRealVector (F : Lp (HilbertVec d) 2 μ) (v : Fin d → Lp ℂ 2 μ) :
    inner ℝ F (rieszRealVector v) =
      (∑ i, inner ℂ (rieszComplexCoordinate i F) (v i)).re := by
  rw [L2.inner_def]
  change (∫ ω, inner ℝ (F ω) (rieszRealVector v ω) ∂μ) =
    Complex.reCLM (∑ i, inner ℂ (rieszComplexCoordinate i F) (v i))
  rw [map_sum]
  have hi (i : Fin d) : Integrable (fun ω => inner ℂ (rieszComplexCoordinate i F ω) (v i ω)) μ :=
    L2.integrable_inner (𝕜 := ℂ) (rieszComplexCoordinate i F) (v i)
  have he (i : Fin d) :
      Complex.reCLM (inner ℂ (rieszComplexCoordinate i F) (v i)) =
        ∫ ω, (inner ℂ (rieszComplexCoordinate i F ω) (v i ω)).re ∂μ := by
    rw [L2.inner_def]
    exact (integral_re (hi i)).symm
  simp_rw [he]
  have hs : (∫ ω, ∑ i, (inner ℂ (rieszComplexCoordinate i F ω) (v i ω)).re ∂μ) =
      ∑ i, ∫ ω, (inner ℂ (rieszComplexCoordinate i F ω) (v i ω)).re ∂μ :=
    integral_finsetSum _ (fun i _ => (hi i).re)
  rw [← hs]
  apply integral_congr_ae
  filter_upwards [ae_rieszRealVector v, ae_all_iff.2 (fun i => ae_rieszComplexCoordinate i F)]
    with ω h₁ h₂
  rw [h₁, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [h₂]
  simp [Complex.mul_re]

end SpontaneousStochasticity.Riesz
