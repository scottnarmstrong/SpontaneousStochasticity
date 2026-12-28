module

public import SpontaneousStochasticity.Yaglom.Sphere.Measure
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Continuous

/-! # Second moments of the normalized direction measure -/

public section

open MeasureTheory Metric Set
open scoped BigOperators

namespace SpontaneousStochasticity.Yaglom.Sphere

variable {d : ℕ}

private theorem integrable_dirMeasure_continuous (hd : 1 ≤ d) {a : S d → ℝ}
    (ha : Continuous a) : Integrable a (dirMeasure d) := by
  let := dirMeasure_isProbabilityMeasure hd
  exact ha.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace a)

private theorem continuous_coord (i : Fin d) : Continuous (fun e : S d ↦ e.1 i) :=
  (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val

private theorem integrable_dirMeasure_coord_mul (hd : 1 ≤ d) (i j : Fin d) :
    Integrable (fun e : S d ↦ e.1 i * e.1 j) (dirMeasure d) :=
  integrable_dirMeasure_continuous hd ((continuous_coord i).mul (continuous_coord j))

private theorem integral_coord_mul_eq_zero {i j : Fin d} (hij : i ≠ j) :
    ∫ e : S d, e.1 i * e.1 j ∂dirMeasure d = 0 := by
  classical
  let f : E d ≃ₗᵢ[ℝ] E d :=
    LinearIsometryEquiv.piLpCongrRight 2 fun k ↦
      if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
  have hf (e : S d) :
      (sphereIsometry f e).1 i * (sphereIsometry f e).1 j = -(e.1 i * e.1 j) := by
    change (f e.1) i * (f e.1) j = _
    simp [f, Ne.symm hij]
  have h := integral_dirMeasure_isometry f (fun e ↦ e.1 i * e.1 j)
  simp only [hf, integral_neg] at h
  linarith

private theorem integral_coord_sq_eq (i j : Fin d) :
    ∫ e : S d, (e.1 i) ^ 2 ∂dirMeasure d = ∫ e : S d, (e.1 j) ^ 2 ∂dirMeasure d := by
  let f : E d ≃ₗᵢ[ℝ] E d := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  have hf (e : S d) : (sphereIsometry f e).1 i = e.1 j := by
    change (f e.1) i = e.1 j
    simp [f, Equiv.piCongrLeft']
  simpa only [hf] using (integral_dirMeasure_isometry f (fun e ↦ (e.1 i) ^ 2)).symm

private theorem integral_coord_sq (hd : 1 ≤ d) (i : Fin d) :
    ∫ e : S d, (e.1 i) ^ 2 ∂dirMeasure d = 1 / (d : ℝ) := by
  let := dirMeasure_isProbabilityMeasure hd
  have hsum (e : S d) : ∑ j : Fin d, (e.1 j) ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, norm_direction, one_pow]
  have h : (d : ℝ) * (∫ e : S d, (e.1 i) ^ 2 ∂dirMeasure d) = 1 := calc
    _ = ∑ j : Fin d, ∫ e : S d, (e.1 j) ^ 2 ∂dirMeasure d := by
      simp only [fun j : Fin d ↦ integral_coord_sq_eq j i, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ∫ e : S d, ∑ j : Fin d, (e.1 j) ^ 2 ∂dirMeasure d := by
      apply (integral_finsetSum _ fun j _ ↦ ?_).symm
      simpa only [pow_two] using integrable_dirMeasure_coord_mul hd j j
    _ = 1 := by simp [hsum]
  exact (eq_div_iff (Nat.cast_pos.mpr hd).ne').mpr (by rwa [mul_comm])

private theorem inner_sq_coord_sum (e z : E d) :
    (inner ℝ e z) ^ 2 = ∑ i : Fin d, ∑ j : Fin d, (e i * e j) * (z i * z j) := by
  simp only [PiLp.inner_apply, Real.inner_apply, pow_two,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private theorem weighted_coord_moment (hd : 1 ≤ d) (i : Fin d) (c : Fin d → ℝ) :
    ∑ j : Fin d, (∫ e : S d, e.1 i * e.1 j ∂dirMeasure d) * c j =
      c i / (d : ℝ) := by
  rw [Finset.sum_eq_single i]
  · have h : (∫ e : S d, e.1 i * e.1 i ∂dirMeasure d) = 1 / (d : ℝ) := by
      simpa only [pow_two] using integral_coord_sq hd i
    rw [h]
    ring
  · intro j _ hj
    rw [integral_coord_mul_eq_zero hj.symm, zero_mul]
  · simp

/-- The directional second moment is integrable and equals the squared norm divided by dimension. -/
theorem dirMeasure_second_moment (hd : 1 ≤ d) (z : E d) :
    Integrable (fun e : S d ↦ (inner ℝ e.1 z) ^ 2) (dirMeasure d) ∧
      ∫ e : S d, (inner ℝ e.1 z) ^ 2 ∂dirMeasure d = ‖z‖ ^ 2 / (d : ℝ) := by
  classical
  have hi (i j : Fin d) :
      Integrable (fun e : S d ↦ (e.1 i * e.1 j) * (z i * z j)) (dirMeasure d) :=
    (integrable_dirMeasure_coord_mul hd i j).mul_const _
  refine ⟨integrable_dirMeasure_continuous hd (by fun_prop), ?_⟩
  have hdiag (i : Fin d) :
      ∑ j : Fin d, (∫ e : S d, e.1 i * e.1 j ∂dirMeasure d) * (z i * z j) =
        (z i) ^ 2 / (d : ℝ) := by
    simpa only [pow_two] using weighted_coord_moment hd i (fun j ↦ z i * z j)
  simp_rw [inner_sq_coord_sum,
    integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j),
    integral_finsetSum _ (fun j _ ↦ hi _ j), integral_mul_const, hdiag,
    EuclideanSpace.real_norm_sq_eq, Finset.sum_div]

private theorem integrable_coord_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {Z : X → E d} (hZ : MemLp Z 2 μ) (i j : Fin d) :
    Integrable (fun x ↦ Z x i * Z x j) μ := by
  have hc (k : Fin d) : AEStronglyMeasurable (fun x ↦ Z x k) μ :=
    (PiLp.continuous_apply 2 _ k).comp_aestronglyMeasurable hZ.aestronglyMeasurable
  refine ((memLp_two_iff_integrable_sq_norm hZ.aestronglyMeasurable).mp hZ).mono'
    ((hc i).mul (hc j)) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, pow_two]
  exact mul_le_mul (PiLp.norm_apply_le (Z x) i) (PiLp.norm_apply_le (Z x) j)
    (norm_nonneg _) (norm_nonneg _)

/-- The directional second moment of an L² vector field over an arbitrary measure space.

The finite coordinate expansion allows both integrations to be taken term by term. -/
theorem dirMeasure_second_moment_memLp (hd : 1 ≤ d) {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (Z : X → E d) (hZ : MemLp Z 2 μ) :
    Integrable (fun e : S d ↦ ∫ x, (inner ℝ e.1 (Z x)) ^ 2 ∂μ) (dirMeasure d) ∧
      ∫ e : S d, (∫ x, (inner ℝ e.1 (Z x)) ^ 2 ∂μ) ∂dirMeasure d =
        (∫ x, ‖Z x‖ ^ 2 ∂μ) / (d : ℝ) := by
  classical
  let c (i j : Fin d) : ℝ := ∫ x, Z x i * Z x j ∂μ
  have hinner (e : S d) :
      ∫ x, (inner ℝ e.1 (Z x)) ^ 2 ∂μ =
        ∑ i : Fin d, ∑ j : Fin d, (e.1 i * e.1 j) * c i j := by
    have hi (i j : Fin d) := (integrable_coord_mul hZ i j).const_mul (e.1 i * e.1 j)
    simp_rw [inner_sq_coord_sum,
      integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j),
      integral_finsetSum _ (fun j _ ↦ hi _ j), integral_const_mul, c]
  simp_rw [hinner]
  have hi (i j : Fin d) := (integrable_dirMeasure_coord_mul hd i j).mul_const (c i j)
  refine ⟨integrable_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j), ?_⟩
  simp_rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j),
    integral_finsetSum _ (fun j _ ↦ hi _ j), integral_mul_const,
    fun i ↦ weighted_coord_moment hd i (c i)]
  rw [← Finset.sum_div]
  congr 1
  simp_rw [c, EuclideanSpace.real_norm_sq_eq, pow_two,
    integral_finsetSum _ (fun i _ ↦ integrable_coord_mul hZ i i)]

/-- Antipodal symmetry reduces the odd normal flux to minus four times the original flux. -/
theorem integral_odd_normal (F : E d → E d) (r : ℝ)
    (hF : Integrable (fun e : S d ↦ inner ℝ (F (r • e.1)) e.1) (dirMeasure d)) :
    ∫ e : S d, -2 * inner ℝ (F (r • e.1) - F (-(r • e.1))) e.1 ∂dirMeasure d =
      -4 * ∫ e : S d, inner ℝ (F (r • e.1)) e.1 ∂dirMeasure d := by
  let f : S d → ℝ := fun e ↦ inner ℝ (F (r • e.1)) e.1
  let A := sphereIsometry (LinearIsometryEquiv.neg ℝ (E := E d))
  have hA (e : S d) : f (A e) = -inner ℝ (F (-(r • e.1))) e.1 := by
    change inner ℝ (F (r • -e.1)) (-e.1) = _
    rw [smul_neg, inner_neg_right]
  have hg : Integrable (fun e : S d ↦ inner ℝ (F (-(r • e.1))) e.1) (dirMeasure d) := by
    have hh := (measurePreserving_dirMeasure_isometry
      (LinearIsometryEquiv.neg ℝ (E := E d))).integrable_comp_emb A.measurableEmbedding
      (g := f)
    have hh' : Integrable (fun e ↦ f (A e)) (dirMeasure d) := hh.mpr hF
    simp_rw [hA] at hh'
    exact hh'.neg.congr (Filter.Eventually.of_forall fun _ ↦ neg_neg _)
  have hh : ∫ e : S d, -inner ℝ (F (-(r • e.1))) e.1 ∂dirMeasure d =
      ∫ e : S d, inner ℝ (F (r • e.1)) e.1 ∂dirMeasure d := by
    simpa only [← hA] using integral_dirMeasure_isometry (LinearIsometryEquiv.neg ℝ) f
  simp_rw [inner_sub_left, integral_const_mul, integral_sub hF hg]
  rw [integral_neg] at hh
  linarith

end SpontaneousStochasticity.Yaglom.Sphere
