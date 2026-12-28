module

public import SpontaneousStochasticity.Contain.PowerEnergy
public import Homogenization.Sobolev.Foundations.Cutoff.Euclidean
import SpontaneousStochasticity.Contain.Sobolev
import Homogenization.Sobolev.Foundations.QuantitativeCutoff
import Homogenization.Sobolev.Foundations.DifferenceQuotient
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.Geometry
import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.HarmonicReplacement
import Homogenization.Book.Ch01.Theorems.MeanSquareDeviation

/-! # The Sobolev step of the local maximum iteration -/

public section

namespace SpontaneousStochasticity.Contain

open Homogenization Homogenization.Book.Ch02 MeasureTheory Filter Set
open DivergenceFormProcess.Form DivergenceFormProcess.Decay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

variable {d : ℕ}

private theorem containment_power_gradient_norm {U : Set (Vec d)}
    {u : H1Function U} {v : Vec d → ℝ} (hv : MemLp v 2 (volume.restrict U))
    {P : ℝ} (hP : 0 ≤ P)
    (h : (∫ x in U, vecNormSq (u.grad x)) ≤ P ^ 2 * ∫ x in U, v x ^ 2) :
    eLpNorm (fun x => vecNorm (u.grad x)) 2 (volume.restrict U) ≤
      ENNReal.ofReal P * eLpNorm v 2 (volume.restrict U) := by
  have hgrad : MemLp (fun x => vecNorm (u.grad x)) 2 (volume.restrict U) := by
    have hh := (memHilbertVectorL2_hilbertifyVecField u.grad_memVectorL2).norm
    apply hh.ae_eq
    filter_upwards with x
    change ‖HilbertVec.ofVec (u.grad x)‖ = vecNorm (u.grad x)
    rw [← euclideanNorm_eq_norm_ofVec,
      ← sq_eq_sq₀ (euclideanNorm_nonneg _) (vecNorm_nonneg _), euclideanNorm_sq, vecNorm_sq_eq_vecNormSq]
  have he := toReal_eLpNorm_two_sq_eq_integral_sq hgrad
  simp_rw [vecNorm_sq_eq_vecNormSq] at he
  rw [← he, ← toReal_eLpNorm_two_sq_eq_integral_sq hv, ← mul_pow] at h
  have hreal := (sq_le_sq₀ ENNReal.toReal_nonneg (mul_nonneg hP ENNReal.toReal_nonneg)).1 h
  apply (ENNReal.toReal_le_toReal hgrad.eLpNorm_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv.eLpNorm_ne_top)).1
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hP] using hreal

/-- The subcritical gain on two concentric balls, in unnormalized norms.
The contrast appears linearly at each step. -/
theorem containment_exists_moser_step (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) {r R : ℝ}, 0 < r → r < R →
      ∀ {nu A : ℝ}, 0 < nu → nu ≤ A →
      ∀ {a : CoeffField d}, Measurable a →
      (∀ x ∈ euclideanBall z R, matrixOperatorNorm (a x) ≤ A) →
      (∀ x ∈ euclideanBall z R, ∀ p,
        vecDot (matVecMul (a x) p) p = nu * vecNormSq p) →
      ∀ {u : H1Function (euclideanBall z R)},
      IsWeakMatrixSubsolution a (euclideanBall z R) u →
      ∀ {M : ℝ}, 0 ≤ M →
      (∀ᵐ x ∂volume.restrict (euclideanBall z R), 0 ≤ u.toFun x ∧ u.toFun x ≤ M) →
      ∀ {s : ℝ}, 1 ≤ s →
      eLpNorm (fun x => u.toFun x ^ s) (ENNReal.ofReal (2 * d / (d - 1)))
          (volume.restrict (euclideanBall z r)) ≤
        ENNReal.ofReal (C * s * (A / nu) / (R - r)) *
          (volume (euclideanBall z R) ^ ((2 * (d : ℝ))⁻¹) *
            eLpNorm (fun x => u.toFun x ^ s) 2 (volume.restrict (euclideanBall z R))) := by
  obtain ⟨S, hSob⟩ := containment_sobolev_gain d hd
  let G := ((d : ℝ) + 1) * max 1 (quantitativeBallCutoffGradientConst d)
  let C := ((S : ℝ) + 1) * 4 * G
  have hG : 0 < G := mul_pos (by positivity) (zero_lt_one.trans_le (le_max_left _ _))
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro z r R hr hrR nu A hnu hA a ham ha hquad u hu M hM huM s hs
  let U := euclideanBall z R
  let V := euclideanBall z r
  let η := QuantitativeBallCutoff.canonical z r R hr hrR
  let K := G / (R - r)
  have hR := hr.trans hrR
  have hgap := sub_pos.mpr hrR
  have hU : IsOpenBoundedConvexDomain U := isOpenBoundedConvexDomain_euclideanBall z hR
  have hVU : V ⊆ U := fun x hx => hx.trans (pow_lt_pow_left₀ hrR hr.le (by norm_num))
  have hK : 0 ≤ K := div_nonneg hG.le hgap.le
  have hgrad x : vecNormSq (fun i => (fderiv ℝ η.toFun x) (basisVec i)) ≤ K ^ 2 := by
    have hb := η.gradient_bound x
    have hc : ‖fderiv ℝ η.toFun x‖ ≤ max 1 (quantitativeBallCutoffGradientConst d) / (R - r) :=
      hb.trans (div_le_div_of_nonneg_right (le_max_right _ _) hgap.le)
    refine (vecNormSq_fderiv_le_of_norm_fderiv_le ((norm_nonneg _).trans hc) hc).trans ?_
    have hd' : (d : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
    exact (mul_le_mul_of_nonneg_right hd' (sq_nonneg _)).trans_eq (by dsimp only [K, G]; ring)
  obtain ⟨w, hw, henergy⟩ := containment_power_cutoff_energy hU hnu hA ham ha hquad hu
    hM huM hs η.smooth η.hasCompactSupport η.support_subset
  let f (x : Vec d) := u.toFun x ^ s
  have hf : MemLp f 2 (volume.restrict U) := by
    let : IsFiniteMeasure (volume.restrict U) := hU.isFiniteMeasure_restrict_volume
    refine MemLp.of_bound
      ((Real.continuous_rpow_const (by linarith : 0 ≤ s)).comp_aestronglyMeasurable
        u.memL2.aestronglyMeasurable) (M ^ s) ?_
    filter_upwards [huM] with x hx
    dsimp only [f]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.1 _)]
    exact Real.rpow_le_rpow hx.1 hx.2 (by linarith)
  have hB : IntegrableOn
      (fun x => f x ^ 2 * vecNormSq (fun i => (fderiv ℝ η.toFun x) (basisVec i))) U := by
    have h : MemLp (fun x => vecNormSq (fun i => (fderiv ℝ η.toFun x) (basisVec i))) ∞
        (volume.restrict U) :=
      ((continuous_gradSq η.smooth).memLp_of_hasCompactSupport
        (μ := volume) (hasCompactSupport_gradSq η.hasCompactSupport)).restrict U
    exact (hf.integrable_sq.mul_of_top_right h).congr (Filter.Eventually.of_forall fun x => mul_comm _ _)
  have hBbound : (∫ x in U, u.toFun x ^ (2 * s) *
      vecNormSq (fun i => (fderiv ℝ η.toFun x) (basisVec i))) ≤ K ^ 2 * ∫ x in U, f x ^ 2 := by
    have heq : ∀ᵐ x ∂volume.restrict U, u.toFun x ^ (2 * s) = f x ^ 2 := by
      filter_upwards [huM] with x hx
      dsimp only [f]
      rw [← Real.rpow_mul_natCast hx.1]
      congr 1
      norm_num
      ring
    rw [integral_congr_ae (heq.mono fun x hx => congrArg (· *
      vecNormSq (fun i => (fderiv ℝ η.toFun x) (basisVec i))) hx), ← integral_const_mul]
    apply integral_mono hB (hf.integrable_sq.const_mul _)
    intro x
    exact (mul_le_mul_of_nonneg_left (hgrad x) (sq_nonneg _)).trans_eq (mul_comm _ _)
  have hp0 : 0 ≤ 4 * s * (A / nu) * K :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (div_nonneg (hnu.le.trans hA) hnu.le)) hK
  have hp : (∫ x in U, vecNormSq (w.toH1Function.grad x)) ≤
      (4 * s * (A / nu) * K) ^ 2 * ∫ x in U, f x ^ 2 := by
    have hb := henergy.trans (mul_le_mul_of_nonneg_left hBbound (by positivity))
    have hnon := integral_nonneg (μ := volume.restrict U) (fun x => sq_nonneg (f x))
    nlinarith only [hb, mul_nonneg (sq_nonneg (s * (A / nu) * K)) hnon]
  have hgradNorm := containment_power_gradient_norm hf hp0 hp
  have hinner :
      eLpNorm f (ENNReal.ofReal (2 * d / (d - 1))) (volume.restrict V) ≤
      eLpNorm w.toH1Function.toFun (ENNReal.ofReal (2 * d / (d - 1))) (volume.restrict U) := by
    have heq : f =ᵐ[volume.restrict V] w.toH1Function.toFun := by
      filter_upwards [ae_restrict_mem (isOpen_euclideanBall z r).measurableSet] with x hx
      rw [hw, η.eq_one_on_inner x hx, one_mul]
    rw [eLpNorm_congr_ae heq]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hVU le_rfl)
  have hresult := hinner.trans (hSob hU.isOpen hU.isBoundedDomain.isBounded.measure_lt_top.ne w)
  refine hresult.trans ?_
  calc
    _ ≤ (S : ℝ≥0∞) * (volume U ^ ((2 * (d : ℝ))⁻¹) *
      (ENNReal.ofReal (4 * s * (A / nu) * K) * eLpNorm f 2 (volume.restrict U))) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl hgradNorm)
    _ = ENNReal.ofReal ((S : ℝ) * (4 * s * (A / nu) * K)) *
          (volume U ^ ((2 * (d : ℝ))⁻¹) * eLpNorm f 2 (volume.restrict U)) := by
      rw [ENNReal.ofReal_mul S.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      ac_rfl
    _ ≤ _ := by
      apply mul_le_mul' _ le_rfl
      apply ENNReal.ofReal_le_ofReal
      dsimp only [C, K]
      rw [show (S : ℝ) * (4 * s * (A / nu) * (G / (R - r))) =
        (S : ℝ) * 4 * G * s * (A / nu) / (R - r) by ring]
      have hAn : 0 ≤ A / nu := div_nonneg (hnu.le.trans hA) hnu.le
      gcongr
      exact le_add_of_nonneg_right zero_le_one

end SpontaneousStochasticity.Contain
