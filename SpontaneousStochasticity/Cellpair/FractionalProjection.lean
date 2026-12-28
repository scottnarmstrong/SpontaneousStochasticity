module

public import SpontaneousStochasticity.Cellpair.FractionalCell
public import SpontaneousStochasticity.Cellpair.Projection
import Homogenization.Besov.Poincare.Projection
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # Summing the fractional oscillation over the triadic cells -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization MeasureTheory SpontaneousStochasticity.Fractional
open scoped ENNReal

private theorem cellpair_fractional_kernel_integral {d : ℕ} (θ : ℝ) (f : Vec d → ℝ) :
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal
      ((f x - f y) ^ 2 / ‖HilbertVec.ofVec (x - y)‖ ^ ((d : ℝ) + 2 * θ))) =
      fractionalEnergy θ volume (fun x : EuclideanSpace ℝ (Fin d) => f (WithLp.ofLp x)) := by
  rw [SpontaneousStochasticity.Fractional.fractionalEnergy_euclidean_eq]
  let e := (MeasurableEquiv.toLp 2 (Vec d)).symm
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
  rw [← he.lintegral_comp_emb e.measurableEmbedding]
  apply lintegral_congr
  intro x
  rw [← he.lintegral_comp_emb e.measurableEmbedding]
  apply lintegral_congr
  intro y
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

/-- Scalar Fourier Sobolev control of the unnormalized squared projection error.
The dimension and fractional order fix the constant before the cube or data. -/
theorem exists_cellpair_fractional_projection_sq_le (d : ℕ) [NeZero d] {θ : ℝ}
    (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (Q : Homogenization.TriadicCube d) (n : ℕ)
      (f : Vec d → ℝ) (_ : MemLp f 2 volume) (C : ℝ),
      HasSobolevNormLE θ f C →
      (∫ x in openCubeSet Q, (f x - cubeProjection Q n f x) ^ 2) ≤
        B * (cubeScaleFactor Q / (3 : ℝ) ^ n) ^ (2 * θ) * C ^ 2 := by
  obtain ⟨K, _, hKt, hforward, _⟩ :=
    SpontaneousStochasticity.Fractional.exists_hasSobolevNormLE_fractional_comparison d hθ hθ'
  let A := (Real.sqrt (d : ℝ)) ^ ((d : ℝ) + 2 * θ) / 2
  have hA : 0 ≤ A := by positivity
  refine ⟨A * K.toReal, mul_nonneg hA ENNReal.toReal_nonneg, ?_⟩
  intro Q n f hf C hC
  let S := descendantsAtDepth Q n
  let r := cubeScaleFactor Q / (3 : ℝ) ^ n
  have hr : 0 < r := by
    dsimp only [r]
    rw [cubeScaleFactor_eq_two_mul_cubeRadius]
    positivity [cubeRadius_pos Q]
  let q := (d : ℝ) + 2 * θ
  let W (x y : Vec d) := ENNReal.ofReal ((f x - f y) ^ 2 / ‖HilbertVec.ofVec (x - y)‖ ^ q)
  let p (x : Vec d) := (f x - cubeProjection Q n f x) ^ 2
  let b := ENNReal.ofReal (A * r ^ (2 * θ))
  have hdis : (S : Set (Homogenization.TriadicCube d)).PairwiseDisjoint openCubeSet :=
    fun R hR T hT hn => (pairwiseDisjoint_descendantsAtDepth Q n hR hT hn).mono
      (openCubeSet_subset_cubeSet R) (openCubeSet_subset_cubeSet T)
  have heq (R : Homogenization.TriadicCube d) (hR : R ∈ S) :
      Set.EqOn p (fun x => (f x - cubeAverage R f) ^ 2) (openCubeSet R) := by
    intro x hx
    dsimp only [p]
    rw [cubeProjection_eq_cubeAverage_of_mem_descendantsAtDepth f hR (openCubeSet_subset_cubeSet R hx)]
  have hcell (R : Homogenization.TriadicCube d) (hR : R ∈ S) :
      ∫⁻ x in openCubeSet R, ENNReal.ofReal (p x) ≤
        b * ∫⁻ x in openCubeSet R, ∫⁻ y, W x y := by
    have hfR : MemLp f 2 (volume.restrict (openCubeSet R)) := hf.mono_measure Measure.restrict_le_self
    let : Fact (volume (openCubeSet R) < ⊤) := ⟨volume_openCubeSet_lt_top R⟩
    have hm := ((hfR.sub (memLp_const (cubeAverage R f))).integrable_sq)
    have hfactor :
        (Real.sqrt (d : ℝ) * cubeScaleFactor R) ^ q / (2 * cubeVolume R) =
          A * r ^ (2 * θ) := by
      rw [cubeVolume_eq_scaleFactor_pow, cubeScaleFactor_eq_div_pow_of_mem_descendantsAtDepth hR,
        Real.mul_rpow (Real.sqrt_nonneg _) hr.le]
      change _ ^ ((d : ℝ) + 2 * θ) * r ^ ((d : ℝ) + 2 * θ) / (2 * r ^ d) = _
      rw [Real.rpow_add hr, Real.rpow_natCast]
      dsimp only [A]
      have hrd : r ^ d ≠ 0 := pow_ne_zero _ hr.ne'
      field_simp
    calc
      _ = ∫⁻ x in openCubeSet R, ENNReal.ofReal ((f x - cubeAverage R f) ^ 2) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_openCubeSet R)] with x hx
        rw [heq R hR hx]
      _ = ENNReal.ofReal (∫ x in openCubeSet R, (f x - cubeAverage R f) ^ 2) :=
        (ofReal_integral_eq_lintegral_ofReal hm (Filter.Eventually.of_forall fun _ => sq_nonneg _)).symm
      _ ≤ b * ∫⁻ x in openCubeSet R, ∫⁻ y in openCubeSet R, W x y := by
        have h := cellpair_cell_fractional_sq_le R hθ hfR
        change _ ≤ ENNReal.ofReal ((Real.sqrt (d : ℝ) * cubeScaleFactor R) ^ q /
          (2 * cubeVolume R)) * (∫⁻ x in openCubeSet R, ∫⁻ y in openCubeSet R, W x y) at h
        rw [hfactor] at h
        exact h
      _ ≤ _ := mul_le_mul_right (lintegral_mono fun x =>
        lintegral_mono' Measure.restrict_le_self le_rfl) b
  have hsum : ∫⁻ x in openCubeSet Q, ENNReal.ofReal (p x) ≤ b * ∫⁻ x, ∫⁻ y, W x y := by
    have hpart := ae_eq_openCubeSet_iUnion_cellpair_descendants Q n
    rw [Measure.restrict_congr_set hpart]
    simp only [Finset.mem_coe]
    rw [lintegral_biUnion_finset hdis
      (fun R _ => measurableSet_openCubeSet R)]
    refine (Finset.sum_le_sum hcell).trans ?_
    rw [← Finset.mul_sum, ← lintegral_biUnion_finset hdis
      (fun R _ => measurableSet_openCubeSet R)]
    exact mul_le_mul_right (lintegral_mono' Measure.restrict_le_self le_rfl) b
  have he : (∫⁻ x, ∫⁻ y, W x y) ≤ K * ENNReal.ofReal C ^ 2 :=
    (cellpair_fractional_kernel_integral θ f).trans_le
      ((le_add_left le_rfl : _ ≤ SpontaneousStochasticity.Fractional.fractionalNormSq θ f).trans
        (hforward f C hC))
  have hb : b * (K * ENNReal.ofReal C ^ (2 : ℕ)) =
      ENNReal.ofReal ((A * K.toReal) * r ^ (2 * θ) * C ^ 2) := by
    obtain ⟨_, v, _, _, hCv⟩ := hC
    calc
      _ = ENNReal.ofReal (A * r ^ (2 * θ)) *
          (ENNReal.ofReal K.toReal * ENNReal.ofReal (C ^ 2)) := by
        rw [ENNReal.ofReal_toReal hKt.ne, ENNReal.ofReal_pow ((norm_nonneg v).trans hCv)]
      _ = _ := ?_
    
    rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (mul_nonneg hA (Real.rpow_nonneg hr.le _))]
    congr 1
    ring
  have hproj : Measurable (cubeProjection Q n f) := by
    unfold cubeProjection
    exact Finset.measurable_sum _ fun R _ =>
      measurable_const.piecewise (measurableSet_cubeSet R) measurable_const
  have hpm : AEStronglyMeasurable p (volume.restrict (openCubeSet Q)) :=
    (hf.aestronglyMeasurable.mono_measure Measure.restrict_le_self).sub
      hproj.aestronglyMeasurable |>.pow 2
  have hpi : IntegrableOn p (openCubeSet Q) volume :=
    ⟨hpm, (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _)).2
      ((hsum.trans ((mul_le_mul_right he b).trans_eq hb)).trans_lt ENNReal.ofReal_lt_top)⟩
  change (∫ x in openCubeSet Q, p x) ≤ _
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hpi (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  exact hsum.trans ((mul_le_mul_right he b).trans_eq hb)

end SpontaneousStochasticity.Cellpair
