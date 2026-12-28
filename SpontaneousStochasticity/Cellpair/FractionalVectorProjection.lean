module

public import SpontaneousStochasticity.Cellpair.FractionalProjection
public import SpontaneousStochasticity.Cellpair.ProjectionPairing
import Homogenization.Sobolev.Foundations.DifferenceQuotient

/-! # Vector fractional projection estimates on the real Sobolev carrier -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization MeasureTheory Fractional
open scoped ENNReal

private theorem cellpair_vector_L2_sq_eq_coords {d : ℕ} {U : Set (Vec d)}
    {F : Vec d → Vec d} (hF : MemVectorL2 U F) :
    ‖toHilbertVectorL2OfVecField hF‖ ^ 2 = ∑ i : Fin d, ∫ x in U, (F x i) ^ 2 := by
  rw [cellpair_vector_L2_sq_eq]
  simp_rw [HilbertVec.norm_sq_eq_sum_sq]
  change (∫ x in U, ∑ i : Fin d, (F x i) ^ 2) = _
  exact integral_finsetSum Finset.univ (fun i _ => (hF.eval i).integrable_sq)

private theorem cellpair_scalar_raw_sq_le_fractional {d : ℕ} (θ : ℝ)
    {f : Vec d → ℝ} (hf : MemLp f 2 volume) :
    ENNReal.ofReal (∫ x, f x ^ 2) ≤ fractionalNormSq θ f := by
  let e := (MeasurableEquiv.toLp 2 (Vec d)).symm
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
  have hL : (∫ x, f x ^ 2) = ∫ y, (f (e y)) ^ 2 :=
    (he.integral_comp' (fun x => f x ^ 2)).symm
  let g : EuclideanSpace ℝ (Fin d) → ℝ := f ∘ e
  have h := toReal_eLpNorm_two_sq_eq_integral_sq (hf.comp_measurePreserving he)
  change (eLpNorm g 2 volume).toReal ^ 2 = ∫ y, (f (e y)) ^ 2 at h
  rw [hL, ← h, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (hf.comp_measurePreserving he).eLpNorm_ne_top]
  change eLpNorm g 2 volume ^ (2 : ℕ) ≤ _
  exact le_add_right le_rfl

/-- Coordinatewise Fourier Sobolev bounds combine in Euclidean (L²).
Both constants are fixed by the dimension and order. -/
theorem exists_cellpair_fractional_vector_projection_le (d : ℕ) [NeZero d] {θ : ℝ}
    (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ B ≥ 0, ∀ (Q : Homogenization.TriadicCube d) (F : Vec d → Vec d)
      (hF : MemLp F 2 volume) (C : Fin d → ℝ),
      (∀ i, HasSobolevNormLE θ (fun x => F x i) (C i)) →
      let hR := hF.mono_measure (Measure.restrict_le_self (s := openCubeSet Q))
      let T := B * Real.sqrt (∑ i, (C i) ^ 2)
      ‖toHilbertVectorL2OfVecField hR‖ ≤ T ∧
        ∀ n : ℕ, ‖toHilbertVectorL2OfVecField
          (hR.sub (memVectorL2_cellpair_projection Q n F))‖ ≤
          T * (cubeScaleFactor Q / (3 : ℝ) ^ n) ^ θ := by
  obtain ⟨A, hA, hproj⟩ := exists_cellpair_fractional_projection_sq_le d hθ hθ'
  obtain ⟨K, _, hKt, hforward, _⟩ := exists_hasSobolevNormLE_fractional_comparison d hθ hθ'
  let B := max A K.toReal
  have hB : 0 ≤ B := hA.trans (le_max_left ..)
  refine ⟨Real.sqrt B, Real.sqrt_nonneg _, ?_⟩
  intro Q F hF C hC
  let hR := hF.mono_measure (Measure.restrict_le_self (s := openCubeSet Q))
  let T := Real.sqrt B * Real.sqrt (∑ i : Fin d, (C i) ^ 2)
  change ‖toHilbertVectorL2OfVecField hR‖ ≤ T ∧ _
  have hT : T ^ 2 = B * ∑ i : Fin d, (C i) ^ 2 := by
    dsimp only [T]
    rw [mul_pow, Real.sq_sqrt hB, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (C i))]
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [cellpair_vector_L2_sq_eq_coords hR, hT, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi0 : 0 ≤ C i := by
      obtain ⟨_, v, _, _, hv⟩ := hC i
      exact (norm_nonneg v).trans hv
    have hc := (cellpair_scalar_raw_sq_le_fractional θ (hF.eval i)).trans
      (hforward _ _ (hC i))
    rw [← ENNReal.ofReal_pow hi0, ← ENNReal.ofReal_toReal hKt.ne,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hc
    exact (setIntegral_le_integral (hF.eval i).integrable_sq (Filter.Eventually.of_forall fun x => sq_nonneg (F x i))).trans
      (((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hc).trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)))
  · intro n
    let r := cubeScaleFactor Q / (3 : ℝ) ^ n
    have hr : 0 < r := by dsimp [r, cubeScaleFactor]; positivity
    change _ ≤ T * r ^ θ
    apply le_of_sq_le_sq _ (by positivity)
    rw [cellpair_vector_L2_sq_eq_coords, mul_pow, hT,
      ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    norm_num
    rw [mul_right_comm B, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h := hproj Q n (fun x => F x i) (hF.eval i) (C i) (hC i)
    rw [show θ * 2 = 2 * θ by ring]
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left A K.toReal) (Real.rpow_nonneg hr.le _)) (sq_nonneg _))

end SpontaneousStochasticity.Cellpair
