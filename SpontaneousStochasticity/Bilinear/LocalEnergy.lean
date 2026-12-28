module

public import Algsuperdiff.Section4.Support.NormalizedL2
public import Homogenization.Ambient.Euclidean
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-! # The unnormalized pairing from normalized patch energy -/

public section

namespace SpontaneousStochasticity.Bilinear

open Algsuperdiff.Section4.Support Homogenization MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

/-- Read the normalized gradient norm in the zero-trace energy estimate. -/
theorem bilinear_gradient_norm_eq {d : ℕ} {W : Set (Vec d)}
    (hV : 0 < (volume W).toReal) (u : H1Function W) :
    Real.sqrt (volume W).toReal *
      normalizedL2On W (fun x => Real.sqrt (vecNormSq (u.grad x))) =
        ‖u.gradToHilbertVectorL2‖ := by
  have hnorm : (fun x => ‖u.gradToHilbertVectorL2 x‖) =ᵐ[volume.restrict W]
      fun x => Real.sqrt (vecNormSq (u.grad x)) := by
    filter_upwards [u.coeFn_gradToHilbertVectorL2] with x hx
    rw [hx]
    exact (euclideanNorm_eq_norm_ofVec (u.grad x)).symm
  have hmem := (Lp.memLp u.gradToHilbertVectorL2).norm.ae_eq hnorm
  rw [← toReal_eLpNorm_eq_sqrt_volume_mul_normalizedL2On hV hmem, Lp.norm_def]
  rw [← eLpNorm_norm _ (Lp.aestronglyMeasurable _), eLpNorm_congr_ae hnorm]

/-- Convert patch energy to the absolute spatial pairing before summing the patches. -/
theorem bilinear_local_cauchy_schwarz {d : ℕ} (W : Set (Vec d)) {ν : ℝ} (hν : 0 ≤ ν)
    (hV : 0 < (volume W).toReal)
    {u v : Vec d → Vec d}
    (hu : MemLp (HilbertVec.ofVec ∘ u) 2 (volume.restrict W))
    (hv : MemLp (HilbertVec.ofVec ∘ v) 2 (volume.restrict W)) :
    let b (f : Vec d → Vec d) (x : Vec d) := Real.sqrt (vecNormSq (f x))
    IntegrableOn (fun x => ν * vecDot (u x) (v x)) W ∧
      (∫ x in W, |ν * vecDot (u x) (v x)|) ≤
        (volume W).toReal * (Real.sqrt ν * normalizedL2On W (b u)) *
          (Real.sqrt ν * normalizedL2On W (b v)) := by
  intro b
  let μ := volume.restrict W
  have hnorm (f : Vec d → Vec d) (x : Vec d) : ‖HilbertVec.ofVec (f x)‖ = b f x :=
    (euclideanNorm_eq_norm_ofVec (f x)).symm
  have hub : MemLp (b u) 2 μ := hu.norm.ae_eq (Filter.Eventually.of_forall (hnorm u))
  have hvb : MemLp (b v) 2 μ := hv.norm.ae_eq (Filter.Eventually.of_forall (hnorm v))
  have hbp : Integrable (fun x => ν * (b u x * b v x)) μ := (hub.integrable_mul hvb).const_mul ν
  have he (x : Vec d) : vecDot (u x) (v x) = inner ℝ (HilbertVec.ofVec (u x)) (HilbertVec.ofVec (v x)) := by
    change (∑ i, u x i * v x i) = _
    simp only [PiLp.inner_apply, Real.inner_apply]
  have hdom (x : Vec d) : |ν * vecDot (u x) (v x)| ≤ ν * (b u x * b v x) := by
    rw [he, abs_mul, abs_of_nonneg hν, ← Real.norm_eq_abs, ← hnorm, ← hnorm]
    exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) hν
  have ha : AEStronglyMeasurable (fun x => ν * vecDot (u x) (v x)) μ := by
    simp_rw [he]
    exact (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable).const_mul _
  have hI : Integrable (fun x => ν * vecDot (u x) (v x)) μ :=
    hbp.mono' ha (Filter.Eventually.of_forall (fun x => by
      simpa only [Real.norm_eq_abs] using hdom x))
  refine ⟨hI, ?_⟩
  have h22 : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg h22
    (Filter.Eventually.of_forall (fun x => Real.sqrt_nonneg (vecNormSq (u x))))
    (Filter.Eventually.of_forall (fun x => Real.sqrt_nonneg (vecNormSq (v x))))
    (show MemLp (b u) (ENNReal.ofReal 2) μ by simpa only [ENNReal.ofReal_ofNat] using hub)
    (show MemLp (b v) (ENNReal.ofReal 2) μ by simpa only [ENNReal.ofReal_ofNat] using hvb)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
  have heval (f : Vec d → Vec d) :
      Real.sqrt (∫ x, b f x ^ 2 ∂μ) =
        Real.sqrt (volume W).toReal * normalizedL2On W (b f) := by
    have hVinv : 0 ≤ (volume W).toReal⁻¹ := inv_nonneg.mpr hV.le
    unfold normalizedL2On volumeAverage
    rw [Real.sqrt_mul hVinv, Real.sqrt_inv, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 hV).ne',
      one_mul]
  calc
    _ ≤ ∫ x, ν * (b u x * b v x) ∂μ :=
      integral_mono hI.abs hbp hdom
    _ ≤ ν * (Real.sqrt (∫ x, b u x ^ 2 ∂μ) * Real.sqrt (∫ x, b v x ^ 2 ∂μ)) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hcs hν
    _ = _ := by
      rw [heval, heval]
      let a := normalizedL2On W (b u)
      let b' := normalizedL2On W (b v)
      let V := (volume W).toReal
      change ν * (Real.sqrt V * a * (Real.sqrt V * b')) =
        V * (Real.sqrt ν * a) * (Real.sqrt ν * b')
      calc
        _ = (Real.sqrt V) ^ 2 * a * b' * ν := by ring
        _ = _ := by
          rw [Real.sq_sqrt hV.le]
          linear_combination -(V * a * b') * Real.sq_sqrt hν

end SpontaneousStochasticity.Bilinear
