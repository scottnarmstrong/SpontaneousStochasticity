module

public import SpontaneousStochasticity.Contain.Subsolution
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import SpontaneousStochasticity.Contain.BoundedComposition
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSplitMass
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.ExponentialWeight
import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.WeakInteriorDQ.EnergyHalf
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Power tests for a bounded discounted subsolution -/

public section

namespace SpontaneousStochasticity.Contain

open Homogenization Homogenization.Book.Ch02 MeasureTheory Filter
open DivergenceFormProcess.Form DivergenceFormProcess.Decay
open scoped ENNReal

variable {d : ℕ} {U : Set (Vec d)}

private theorem containment_flux_memL2 {a : CoeffField d} {A : ℝ} (hU : MeasurableSet U)
    (ham : Measurable a) (ha : ∀ x ∈ U, matrixOperatorNorm (a x) ≤ A)
    (u : H1Function U) :
    MemVectorL2 U (fun x => matVecMul (a x) (u.grad x)) := by
  apply MemLp.of_eval
  intro i
  change MemLp (fun x => ∑ j : Fin d, a x i j * u.grad x j) 2 (volume.restrict U)
  apply memLp_finsetSum
  intro j _
  have hm : MemLp (fun x => a x i j) ∞ (volume.restrict U) := by
    refine memLp_top_of_bound
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp ham)).aestronglyMeasurable A ?_
    filter_upwards [ae_restrict_mem hU] with x hx
    exact (abs_entry_le_matrixOperatorNorm (a x) i j).trans (ha x hx)
  exact hm.fun_mul (u.gradMemL2 j)

private theorem containment_flux_cross_lower {nu A e w : ℝ} (hnu : 0 < nu)
    {a : Mat d} (ha : matrixOperatorNorm a ≤ A) (p q : Vec d) :
    -(2 * e * w * vecDot (matVecMul a p) q) ≤
      nu / 2 * (e ^ 2 * vecNormSq p) + (2 * A ^ 2 / nu) * (w ^ 2 * vecNormSq q) := by
  have hb : |vecDot (matVecMul a p) q| ≤ A * vecNorm p * vecNorm q :=
    (abs_vecDot_le_vecNorm_mul_vecNorm _ _).trans
      (mul_le_mul_of_nonneg_right
        ((vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm _ _).trans
          (mul_le_mul_of_nonneg_right ha (vecNorm_nonneg p))) (vecNorm_nonneg q))
  let x := |e| * vecNorm p
  let y := A * (|w| * vecNorm q)
  calc
    _ ≤ |2 * e * w * vecDot (matVecMul a p) q| := neg_le_abs _
    _ ≤ 2 * |e| * |w| * (A * vecNorm p * vecNorm q) := by
      simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
      exact mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 2 * x * y := by dsimp [x, y]; ring
    _ ≤ nu / 2 * x ^ 2 + 2 * y ^ 2 / nu := by
      apply (mul_le_mul_iff_right₀ hnu).1
      rw [mul_add, mul_div_cancel₀ _ hnu.ne']
      nlinarith only [sq_nonneg (nu * x - 2 * y)]
    _ = _ := by
      dsimp only [x, y]
      rw [mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, vecNorm_sq_eq_vecNormSq, vecNorm_sq_eq_vecNormSq]
      ring

private theorem containment_power_test_integrand {s t nu η : ℝ} (hs : 1 ≤ s)
    (ht : 0 ≤ t) (a : Mat d) (p D : Vec d)
    (hquad : ∀ v, vecDot (matVecMul a v) v = nu * vecNormSq v) :
    let v := (s * t ^ (s - 1)) • p
    let f := (2 * s - 1) * t ^ (2 * s - 2)
    s ^ 2 * vecDot (matVecMul a p) (η ^ 2 • (f • p) + (2 * η * t ^ (2 * s - 1)) • D) =
      (2 * s - 1) * nu * (η ^ 2 * vecNormSq v) +
        2 * η * (s * t ^ s) * vecDot (matVecMul a v) D := by
  intro v f
  have hpowsq : (t ^ (s - 1)) ^ (2 : ℕ) = t ^ (2 * s - 2) := by
    rw [← Real.rpow_mul_natCast ht]
    congr 1
    norm_num
    ring
  have hpowadd : t ^ s * t ^ (s - 1) = t ^ (2 * s - 1) := by
    rw [← Real.rpow_add_of_nonneg ht (by linarith) (by linarith)]
    congr 1
    ring
  dsimp only [v, f]
  rw [vecDot_add_right, vecDot_smul_right, vecDot_smul_right, vecDot_smul_right,
    hquad, vecNormSq_smul, matVecMul_smul, vecDot_smul_left, mul_pow, hpowsq, ← hpowadd]
  ring

/-- The subsolution power test for either sign of the skew part. Setting
(s=p/2) gives the bound (3p^2(A/
u)^2) of the stated form. -/
theorem containment_power_cutoff_energy (hU : IsOpenBoundedConvexDomain U)
    {nu A : ℝ} (hnu : 0 < nu) (hA : nu ≤ A)
    {a : CoeffField d} (ham : Measurable a)
    (ha : ∀ x ∈ U, matrixOperatorNorm (a x) ≤ A)
    (hquad : ∀ x ∈ U, ∀ p, vecDot (matVecMul (a x) p) p = nu * vecNormSq p)
    {u : H1Function U}
    (hu : IsWeakMatrixSubsolution a U u)
    {M : ℝ} (hM : 0 ≤ M) (huM : ∀ᵐ x ∂volume.restrict U, 0 ≤ u.toFun x ∧ u.toFun x ≤ M)
    {s : ℝ} (hs : 1 ≤ s) {η : Vec d → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hηC : HasCompactSupport η) (hηU : tsupport η ⊆ U) :
    ∃ V : H10Function U,
      (∀ x, V.toH1Function.toFun x = η x * u.toFun x ^ s) ∧
      (∫ x in U, vecNormSq (V.toH1Function.grad x)) ≤
        12 * s ^ 2 * (A / nu) ^ 2 *
          ∫ x in U, u.toFun x ^ (2 * s) * vecNormSq (fun i => (fderiv ℝ η x) (basisVec i)) := by
  have habs : ∀ᵐ x ∂volume.restrict U, |u.toFun x| ≤ M :=
    huM.mono fun _ hx => (abs_of_nonneg hx.1).symm ▸ hx.2
  obtain ⟨v, hv, hvg⟩ := containment_exists_bounded_h1_comp hU u hM habs
    (Real.contDiff_rpow_const_of_le (n := 1) (by simpa using hs))
  obtain ⟨f, hf, hfg⟩ := containment_exists_bounded_h1_comp hU u hM habs
    (Real.contDiff_rpow_const_of_le (p := 2 * s - 1) (n := 1) (by norm_num; linarith))
  obtain ⟨V, hV, hVg⟩ := isAdmissibleMultiplier_of_tsupport_subset hU v hη hηC hηU
  obtain ⟨φ, hφ, hφg⟩ := isAdmissibleMultiplier_sq_of_tsupport_subset hU f hη hηC hηU
  let μ := volumeMeasureOn U
  let D (x : Vec d) (i : Fin d) : ℝ := (fderiv ℝ η x) (basisVec i)
  let E (x : Vec d) := η x ^ 2 * vecNormSq (v.grad x)
  let B (x : Vec d) := v.toFun x ^ 2 * vecNormSq (D x)
  let F (x : Vec d) := s ^ 2 * vecDot (matVecMul (a x) (u.grad x)) (φ.toH1Function.grad x)
  have hEi : Integrable E μ :=
    WeakPoissonEquationOn.integrableOn_sq_cutoff_vecNormSq_of_memVectorL2
      v.grad_memVectorL2 hη hηC
  have hBi : Integrable B μ := integrable_sq_mul_memLpTop
    (((continuous_gradSq hη).memLp_of_hasCompactSupport (hasCompactSupport_gradSq hηC)).restrict U)
  have hFi : Integrable F μ := (integrableOn_vecDot_of_memVectorL2
    (containment_flux_memL2 hU.isOpen.measurableSet ham ha u)
    φ.toH1Function.grad_memVectorL2).const_mul _
  have hFn : (∫ x, F x ∂μ) ≤ 0 := by
    dsimp only [F]
    rw [integral_const_mul]
    apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    apply hu φ
    filter_upwards [huM] with x hx
    rw [hφ, hf]
    dsimp only
    exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hx.1 _)
  have hpoint : ∀ᵐ x ∂μ, nu / 2 * E x - (2 * (A / nu) ^ 2 * s ^ 2 * nu) * B x ≤ F x := by
    filter_upwards [huM, hφg, ae_restrict_mem hU.isOpen.measurableSet] with x hx hxφ hxU
    have hvgrad : v.grad x = (s * u.toFun x ^ (s - 1)) • u.grad x := by
      funext i
      simp only [hvg, Real.deriv_rpow_const, Pi.smul_apply, smul_eq_mul]
    have hφgrad : φ.toH1Function.grad x =
        η x ^ 2 • (((2 * s - 1) * u.toFun x ^ (2 * s - 2)) • u.grad x) +
          (2 * η x * u.toFun x ^ (2 * s - 1)) • D x := by
      funext i
      rw [hxφ, hfg, hf]
      dsimp only
      rw [fderiv_sq_apply hη]
      simp only [Real.deriv_rpow_const, show 2 * s - 1 - 1 = 2 * s - 2 by ring, D,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hF : F x = (2 * s - 1) * nu * E x +
        2 * η x * (s * v.toFun x) * vecDot (matVecMul (a x) (v.grad x)) (D x) := by
      dsimp only [F, E]
      rw [hφgrad, hvgrad, hv]
      exact containment_power_test_integrand hs hx.1 (a x) (u.grad x) (D x) (hquad x hxU)
    have hY := containment_flux_cross_lower hnu (ha x hxU) (v.grad x) (D x)
      (e := η x) (w := s * v.toFun x)
    have hprice : (2 * A ^ 2 / nu) * ((s * v.toFun x) ^ 2 * vecNormSq (D x)) =
        (2 * (A / nu) ^ 2 * s ^ 2 * nu) * B x := by
      dsimp only [B]
      field_simp
    rw [hprice] at hY
    have hEn : 0 ≤ E x := mul_nonneg (sq_nonneg _) (vecNormSq_nonneg _)
    have hdiag : nu * E x ≤ (2 * s - 1) * nu * E x := by
      have h := mul_le_mul_of_nonneg_right (show 1 ≤ 2 * s - 1 by linarith)
        (mul_nonneg hnu.le hEn)
      linarith only [h]
    rw [hF]
    change -(2 * η x * (s * v.toFun x) * vecDot (matVecMul (a x) (v.grad x)) (D x)) ≤
      nu / 2 * E x + _ at hY
    linarith only [hY, hdiag]
  have hI := (integral_mono_ae ((hEi.const_mul (nu / 2)).sub (hBi.const_mul _)) hFi hpoint).trans hFn
  change (∫ x, nu / 2 * E x - (2 * (A / nu) ^ 2 * s ^ 2 * nu) * B x ∂μ) ≤ 0 at hI
  rw [integral_sub (hEi.const_mul _) (hBi.const_mul _), integral_const_mul, integral_const_mul] at hI
  have hE : (∫ x, E x ∂μ) ≤ 4 * s ^ 2 * (A / nu) ^ 2 * ∫ x, B x ∂μ := by
    apply (mul_le_mul_iff_right₀ hnu).1
    linarith only [hI]
  refine ⟨V, fun x => by rw [hV, hv], ?_⟩
  have hVpoint : ∀ᵐ x ∂μ, vecNormSq (V.toH1Function.grad x) ≤ 2 * E x + 2 * B x := by
    filter_upwards [hVg] with x hx
    have hgrad : V.toH1Function.grad x = η x • v.grad x + v.toFun x • D x := hx
    rw [hgrad]
    simpa only [vecNormSq_smul, E, B, mul_add] using
      vecNormSq_add_le (η x • v.grad x) (v.toFun x • D x)
  have hVint := integral_mono_ae (integrableOn_vecNormSq_h1Grad V.toH1Function)
    ((hEi.const_mul 2).add (hBi.const_mul 2)) hVpoint
  change (∫ x, vecNormSq (V.toH1Function.grad x) ∂μ) ≤ ∫ x, 2 * E x + 2 * B x ∂μ at hVint
  rw [integral_add (hEi.const_mul _) (hBi.const_mul _), integral_const_mul, integral_const_mul] at hVint
  have hprice : 1 ≤ s ^ 2 * (A / nu) ^ 2 := by
    apply one_le_mul_of_one_le_of_one_le
    · nlinarith only [hs]
    · have h := (le_div_iff₀ hnu).2 (by simpa using hA : 1 * nu ≤ A)
      nlinarith only [h]
  have hB0 : 0 ≤ ∫ x, B x ∂μ := integral_nonneg fun x =>
    mul_nonneg (sq_nonneg _) (vecNormSq_nonneg _)
  have hBval : (∫ x, B x ∂μ) =
      ∫ x in U, u.toFun x ^ (2 * s) * vecNormSq (D x) := by
    apply integral_congr_ae
    filter_upwards [huM] with x hx
    dsimp only [B]
    rw [hv]
    dsimp only
    rw [← Real.rpow_mul_natCast hx.1]
    congr 2
    norm_num
    ring
  rw [← hBval]
  change (∫ x, vecNormSq (V.toH1Function.grad x) ∂μ) ≤ _
  have hlow := mul_le_mul_of_nonneg_right hprice hB0
  exact hVint.trans (by nlinarith only [hE, hlow, mul_nonneg hB0 (by positivity : 0 ≤ s ^ 2 * (A / nu) ^ 2)])

end SpontaneousStochasticity.Contain
