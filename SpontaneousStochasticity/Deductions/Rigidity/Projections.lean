module

public import SpontaneousStochasticity.Cellpair.ProjectionPairing
import SpontaneousStochasticity.Cellpair.H1Projection
import Homogenization.Besov.Poincare.Projection
import Homogenization.Geometry.ConvexDomain
import Homogenization.Sobolev.H1.BasicLemmas
import Homogenization.Deterministic.ConstantCoefficientDirichletBesov.PartitionDerivatives
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Triadic projection norms and Poincaré on a union of cells -/

public section

namespace SpontaneousStochasticity.Deductions.Rigidity

open Cellpair Homogenization MeasureTheory
open scoped ENNReal

variable {d : ℕ} {Q : Homogenization.TriadicCube d} {m : ℕ}
  {S : Finset (Homogenization.TriadicCube d)}

theorem cellUnion_subset (hS : S ⊆ descendantsAtDepth Q m) :
    (⋃ R ∈ S, openCubeSet R) ⊆ openCubeSet Q := by
  intro x hx
  obtain ⟨R, hR, hxR⟩ := Set.mem_iUnion₂.mp hx
  exact openCubeSet_subset_of_mem_descendantsAtDepth (hS hR) hxR

private theorem integral_cellUnion (hS : S ⊆ descendantsAtDepth Q m)
    {f : Vec d → ℝ} (hf : IntegrableOn f (openCubeSet Q) volume) :
    (∫ x in ⋃ R ∈ S, openCubeSet R, f x) = ∑ R ∈ S, ∫ x in openCubeSet R, f x :=
  integral_biUnion_finset S (fun R _ => measurableSet_openCubeSet R)
    (fun R hR T hT hRT => (pairwiseDisjoint_descendantsAtDepth Q m (hS hR) (hS hT) hRT).mono
      (openCubeSet_subset_cubeSet R) (openCubeSet_subset_cubeSet T))
    (fun _R hR => hf.mono_set (openCubeSet_subset_of_mem_descendantsAtDepth (hS hR)))

/-- The squared projection norm on a union is the cell-volume-weighted
sum of squared averages. -/
theorem projection_norm_on_union (hS : S ⊆ descendantsAtDepth Q m) (F : Vec d → Vec d)
    (hF : MemVectorL2 (⋃ R ∈ S, openCubeSet R) (cubeProjectionVec Q m F)) :
    ‖toHilbertVectorL2OfVecField hF‖ =
      Real.sqrt (∑ R ∈ S, cubeVolume R *
        ‖HilbertVec.ofVec (volumeAverageVec (openCubeSet R) F)‖ ^ 2) := by
  let f (x : Vec d) := ‖HilbertVec.ofVec (cubeProjectionVec Q m F x)‖ ^ 2
  have hf : IntegrableOn f (openCubeSet Q) volume :=
    (memHilbertVectorL2_hilbertifyVecField (memVectorL2_cellpair_projection Q m F)).norm.integrable_sq
  rw [← Real.sqrt_sq (norm_nonneg _), cellpair_vector_L2_sq_eq hF, integral_cellUnion hS hf]
  apply congrArg Real.sqrt
  apply Finset.sum_congr rfl
  intro R hR
  have he (x : Vec d) (hx : x ∈ openCubeSet R) :
      f x = ‖HilbertVec.ofVec (volumeAverageVec (openCubeSet R) F)‖ ^ 2 := by
    dsimp only [f]
    rw [cubeProjectionVec_eq_openCell_average (hS hR) F hx]
  rw [setIntegral_congr_fun (measurableSet_openCubeSet R) he, integral_const, smul_eq_mul,
    measureReal_restrict_apply_univ, Measure.real, volume_openCubeSet_toReal]

/-- Continuous ambient functions are square-integrable on each bounded cube. -/
theorem continuous_memLp_cell {E : Type*} [NormedAddCommGroup E]
    {f : Vec d → E} (hf : Continuous f) (Q : Homogenization.TriadicCube d) :
    MemLp f 2 (volume.restrict (openCubeSet Q)) := by
  let : IsFiniteMeasure (volume.restrict (openCubeSet Q)) :=
    (isBoundedDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
  obtain ⟨C, hC⟩ := (isBounded_openCubeSet Q).isCompact_closure.exists_bound_of_continuousOn
    hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_mem (measurableSet_openCubeSet Q)).mono fun x hx => hC x (subset_closure hx))

private theorem integral_norm_sq {E : Type*} [NormedAddCommGroup E] {f : Vec d → E}
    {U : Set (Vec d)} (hf : MemLp f 2 (volume.restrict U)) :
    (∫ x in U, ‖f x‖ ^ 2) = (eLpNorm f 2 (volume.restrict U)).toReal ^ 2 := by
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two, ← Real.sqrt_eq_rpow]
  exact (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm

private theorem coord_deriv_sq_le {ψ : Vec d → Vec d} (hψ : Differentiable ℝ ψ)
    (i j : Fin d) (x : Vec d) :
    (fderiv ℝ (fun y => ψ y i) x (basisVec j)) ^ 2 ≤ ‖fderiv ℝ ψ x‖ ^ 2 := by
  have he : fderiv ℝ (fun y => ψ y i) x (basisVec j) = fderiv ℝ ψ x (basisVec j) i := by
    exact congrArg (fun L : Vec d →L[ℝ] ℝ => L (basisVec j))
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).hasFDerivAt.comp x
        (hψ x).hasFDerivAt).fderiv
  rw [he]
  have h := (fderiv ℝ ψ x).le_opNorm (basisVec j)
  rw [Homogenization.norm_basisVec, mul_one] at h
  exact sq_le_sq.mpr (by simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
    (norm_le_pi_norm (fderiv ℝ ψ x (basisVec j)) i).trans h)

/-- The Poincaré estimate uses the derivative norm on the same union as the
projection error. All cells in the union have the same side length. -/
theorem projection_error_on_union (hS : S ⊆ descendantsAtDepth Q m)
    {ψ : Vec d → Vec d} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψU : MemVectorL2 (⋃ R ∈ S, openCubeSet R) ψ)
    (hP : MemVectorL2 (⋃ R ∈ S, openCubeSet R) (cubeProjectionVec Q m ψ)) :
    ‖toHilbertVectorL2OfVecField (hψU.sub hP)‖ ≤
      (Real.sqrt (d : ℝ) / Real.pi * (d : ℝ)) * (cubeScaleFactor Q / (3 : ℝ) ^ m) *
        (eLpNorm (fderiv ℝ ψ) 2 (volume.restrict (⋃ R ∈ S, openCubeSet R))).toReal := by
  let U := ⋃ R ∈ S, openCubeSet R
  let r := cubeScaleFactor Q / (3 : ℝ) ^ m
  let f (x : Vec d) := ‖HilbertVec.ofVec (ψ x - cubeProjectionVec Q m ψ x)‖ ^ 2
  let g (x : Vec d) := ‖fderiv ℝ ψ x‖ ^ 2
  have hψQ := continuous_memLp_cell hψ.continuous Q
  have hDQ := continuous_memLp_cell (hψ.continuous_fderiv (by simp)) Q
  have hf : IntegrableOn f (openCubeSet Q) volume :=
    (memHilbertVectorL2_hilbertifyVecField
      (hψQ.sub (memVectorL2_cellpair_projection Q m ψ))).norm.integrable_sq
  have hg : IntegrableOn g (openCubeSet Q) volume := hDQ.norm.integrable_sq
  have hD (R : Homogenization.TriadicCube d) (hR : R ∈ S) :
      (∫ x in openCubeSet R, f x) ≤ (d : ℝ) * (r / Real.pi) ^ 2 * (d : ℝ) ^ 2 *
        ∫ x in openCubeSet R, g x := by
    let V (i : Fin d) : H1Function (openCubeSet R) :=
      H1Function.ofContDiffOnIsOpenBoundedConvexDomain (isOpenBoundedConvexDomain_openCubeSet R)
        ((contDiff_apply ℝ ℝ i).comp (hψ.of_le (by simp)))
    have he (x : Vec d) (hx : x ∈ openCubeSet R) :
        cubeProjectionVec Q m ψ x = cubeProjectionVec R 0 ψ x := by
      conv_lhs => rw [← Nat.add_zero m]
      funext i
      exact cubeProjection_add_eq_cubeProjection_of_mem_descendantsAtDepth
        (fun y => ψ y i) (hS hR) (openCubeSet_subset_cubeSet R hx)
    have h := integral_cellpair_projection_error_sq_le R 0 V
    dsimp only at h
    change (∫ x in openCubeSet R, ‖HilbertVec.ofVec (ψ x - cubeProjectionVec R 0 ψ x)‖ ^ 2) ≤
      _ * ∑ i : Fin d, ∑ j : Fin d, ∫ x in openCubeSet R,
        (fderiv ℝ (fun y => ψ y i) x (basisVec j)) ^ 2 at h
    rw [pow_zero, div_one, cubeScaleFactor_eq_div_pow_of_mem_descendantsAtDepth (hS hR)] at h
    have hc (i j : Fin d) :
        (∫ x in openCubeSet R, (fderiv ℝ (fun y => ψ y i) x (basisVec j)) ^ 2) ≤
          ∫ x in openCubeSet R, g x :=
      integral_mono ((V i).gradMemL2 j).integrable_sq
        (hg.mono_set (openCubeSet_subset_of_mem_descendantsAtDepth (hS hR)))
        (coord_deriv_sq_le (hψ.differentiable (by simp)) i j)
    calc
      _ = ∫ x in openCubeSet R, ‖HilbertVec.ofVec (ψ x - cubeProjectionVec R 0 ψ x)‖ ^ 2 :=
        setIntegral_congr_fun (measurableSet_openCubeSet R) (fun x hx => by dsimp only [f]; rw [he x hx])
      _ ≤ ((d : ℝ) * (r / Real.pi) ^ 2) * ∑ _i : Fin d, ∑ _j : Fin d,
            ∫ x in openCubeSet R, g x :=
        h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun j _ => hc i j) (by positivity))
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hi : (∫ x in U, f x) ≤ (d : ℝ) * (r / Real.pi) ^ 2 * (d : ℝ) ^ 2 *
      ∫ x in U, g x := by
    rw [integral_cellUnion hS hf, integral_cellUnion hS hg, Finset.mul_sum]
    exact Finset.sum_le_sum hD
  have hnorm := integral_norm_sq (hDQ.mono_measure (Measure.restrict_mono (cellUnion_subset hS) le_rfl))
  change (∫ x in U, g x) = _ at hnorm
  have hsq : ‖toHilbertVectorL2OfVecField (hψU.sub hP)‖ ^ 2 = ∫ x in U, f x :=
    cellpair_vector_L2_sq_eq (hψU.sub hP)
  rw [hnorm, ← hsq] at hi
  have hr : 0 ≤ r := by dsimp only [r, cubeScaleFactor]; positivity
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide)
    (by positivity [Real.pi_pos])
  convert hi using 1
  simp only [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  ring

/-- The Euclidean test norm costs at most a dimensional factor compared to
the norm on the coordinate space in the statement. -/
theorem hilbert_test_norm_le {U : Set (Vec d)} {ψ : Vec d → Vec d} (hψ : MemVectorL2 U ψ) :
    ‖toHilbertVectorL2OfVecField hψ‖ ≤ (d : ℝ) * (eLpNorm ψ 2 (volume.restrict U)).toReal := by
  let h := memHilbertVectorL2_hilbertifyVecField hψ
  change ‖h.toLp _‖ ≤ _
  rw [Lp.norm_def, eLpNorm_congr_ae h.coeFn_toLp]
  have hb := eLpNorm_le_mul_eLpNorm_of_ae_le_mul h.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => HilbertVec.norm_ofVec_le_mul_norm (ψ x)) 2
  have ht := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hψ.eLpNorm_ne_top) hb
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg d)] using ht

end SpontaneousStochasticity.Deductions.Rigidity
