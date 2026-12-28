module

public import SpontaneousStochasticity.CoarseObservables.Multiscale
import SpontaneousStochasticity.Defect.GeometricMoment
import Algsuperdiff.Section3.Provider.ErrorComparison.ToLambdas
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Localization

/-! # Pointwise control for moments on the exceptional event -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization (TriadicCube scalarMatrix)
open Homogenization.Book.Ch02
open CoarseObservables (relativeCoarseEllipticity)

private theorem depthWeight_one (s : ℝ) (n : ℕ) :
    geometricWeight s 1 n = (1 - (3 : ℝ) ^ (-s)) * ((3 : ℝ) ^ (-s)) ^ n := by
  simp only [geometricWeight, geometricDiscount, mul_one]
  exact congrArg (fun x => (1 - (3 : ℝ) ^ (-s)) * x)
    (Real.rpow_mul_natCast (by norm_num) (-s) n)

private theorem depthWeight_two (s : ℝ) (n : ℕ) :
    geometricWeight s 2 n = (1 - ((3 : ℝ) ^ (-s)) ^ 2) * (((3 : ℝ) ^ (-s)) ^ 2) ^ n := by
  have h : (3 : ℝ) ^ (-s * 2) = ((3 : ℝ) ^ (-s)) ^ (2 : ℕ) := by
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_two]
  change (1 - (3 : ℝ) ^ (-s * 2)) * (3 : ℝ) ^ (-s * 2 * (n : ℝ)) = _
  rw [Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3), h]

private theorem weighted_norm_two_le_one {s : ℝ} (hs : 0 < s) {F : ℕ → ℝ}
    (hn : ∀ n, 0 ≤ F n) (hm : Monotone F)
    (h₁ : Summable (fun n => geometricWeight s 1 n * F n ^ ((1 : ℝ) / 2)))
    (h₂ : Summable (fun n => geometricWeight s 2 n * F n)) :
    (∑' n, geometricWeight s 2 n * F n) ≤
      (∑' n, geometricWeight s 1 n * F n ^ ((1 : ℝ) / 2)) ^ 2 := by
  let f (n : ℕ) := F n ^ ((1 : ℝ) / 2)
  have he (n : ℕ) : f n ^ 2 = F n := by
    rw [show f n = F n ^ ((1 : ℝ) / 2) from rfl, ← Real.rpow_two,
      ← Real.rpow_mul (hn n)]
    norm_num
  have ha := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (-s)
  have ha1 : (3 : ℝ) ^ (-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hs)
  have hf (n : ℕ) : 0 ≤ f n := Real.rpow_nonneg (hn n) _
  have hmf : Monotone f := fun i j hij => Real.rpow_le_rpow (hn i) (hm hij) (by norm_num)
  simp_rw [depthWeight_one] at h₁ ⊢
  simp_rw [depthWeight_two] at h₂ ⊢
  have h₂' : Summable (fun n =>
      (1 - ((3 : ℝ) ^ (-s)) ^ 2) * (((3 : ℝ) ^ (-s)) ^ 2) ^ n * f n ^ 2) := by
    simpa only [he] using h₂
  simpa only [he, f] using finiteCutoff_geometric_second_moment_le_sq ha.le ha1 f hf hmf h₁ h₂'

/-- The order-two ellipticity gauges are bounded by the order-one gauges
at the same positive scale exponent. -/
theorem finiteCutoff_ellipticity_two_le_one {d : ℕ} [NeZero d]
    (Q : TriadicCube d) (a : TriadicCoeffFamily d) {s : ℝ} (hs : 0 < s) :
    LambdaSq Q s (.finite 2) a ≤ LambdaSq Q s (.finite 1) a ∧
      (lambdaSq Q s (.finite 2) a)⁻¹ ≤ (lambdaSq Q s (.finite 1) a)⁻¹ := by
  have hk (n : ℕ) : Q.scale - (n : ℤ) ≤ Q.scale := sub_le_self _ (Int.natCast_nonneg n)
  have hscale {m n : ℕ} (hmn : m ≤ n) : Q.scale - (n : ℤ) ≤ Q.scale - (m : ℤ) :=
    sub_le_sub_left (by exact_mod_cast hmn) _
  have h₁ := summable_B_series_pointwiseCoeffField Q a hs (show (0 : ℝ) < 1 by norm_num)
  have hj₁ := summable_sigmaStarInv_series_pointwiseCoeffField Q a hs
    (show (0 : ℝ) < 1 by norm_num)
  have h₂ := summable_B_series_pointwiseCoeffField Q a hs (show (0 : ℝ) < 2 by norm_num)
  have hj₂ := summable_sigmaStarInv_series_pointwiseCoeffField Q a hs
    (show (0 : ℝ) < 2 by norm_num)
  norm_num at h₂ hj₂
  have hB := weighted_norm_two_le_one hs
    (fun n => maxDescendantBMatrixNormAtScale_nonneg Q (hk n) a)
    (fun _ _ hmn => maxDescendantBMatrixNormAtScale_le_of_le a Q (hscale hmn) (hk _)) h₁ h₂
  have hS := weighted_norm_two_le_one hs
    (fun n => maxDescendantSigmaStarInvMatrixNormAtScale_nonneg Q (hk n) a)
    (fun _ _ hmn => maxDescendantSigmaStarInvMatrixNormAtScale_le_of_le a Q (hscale hmn) (hk _)) hj₁ hj₂
  have hs₁ : 0 ≤ s * 1 := by positivity
  have hs₂ : 0 ≤ s * 2 := by positivity
  have hb₁ := LambdaSqFinite_rpow_q_div_two_eq_tsum Q s 1 a (by norm_num) hs₁
  have hb₂ := LambdaSqFinite_rpow_q_div_two_eq_tsum Q s 2 a (by norm_num) hs₂
  have hl₁ := lambdaSqFinite_rpow_neg_q_div_two_eq_tsum Q s 1 a (by norm_num) hs₁
  have hl₂ := lambdaSqFinite_rpow_neg_q_div_two_eq_tsum Q s 2 a (by norm_num) hs₂
  norm_num at hb₂ hl₂
  change Real.rpow (lambdaSqFinite Q s 2 a) (-1) = _ at hl₂
  have hl₂inv := (Real.rpow_neg_one (lambdaSqFinite Q s 2 a)).symm.trans hl₂
  have hb₁sq : (∑' n, geometricWeight s 1 n *
      Real.rpow (maxDescendantBMatrixNormAtScale Q (Q.scale - (n : ℤ)) a) (1 / 2)) ^ 2 =
        LambdaSq Q s (.finite 1) a := by
    rw [← hb₁, ← Real.rpow_two (Real.rpow (LambdaSq Q s (.finite 1) a) (1 / 2))]
    exact (Real.rpow_mul (LambdaSq_finite_nonneg Q a hs (by norm_num : (1 : ℝ) ≤ 1))
      (1 / 2) 2).symm.trans (by norm_num)
  have hl₁sq : (∑' n, geometricWeight s 1 n *
      Real.rpow (maxDescendantSigmaStarInvMatrixNormAtScale Q (Q.scale - (n : ℤ)) a) (1 / 2)) ^ 2 =
        (lambdaSq Q s (.finite 1) a)⁻¹ := by
    rw [← hl₁, ← Real.rpow_two (Real.rpow (lambdaSq Q s (.finite 1) a) (-1 / 2))]
    exact (Real.rpow_mul (lambdaSq_finite_nonneg Q a hs (by norm_num : (1 : ℝ) ≤ 1))
      (-1 / 2) 2).symm.trans (by
        rw [show (-1 / 2 : ℝ) * 2 = -1 by norm_num, Real.rpow_neg_one])
  exact ⟨(le_of_eq hb₂).trans (hB.trans_eq hb₁sq),
    (le_of_eq hl₂inv).trans (hS.trans_eq hl₁sq)⟩

/-- The exceptional-event bound at the unchanged scale index, after converting
the ellipticity gauges to order one. -/
theorem finiteCutoff_defect_sq_le_two_ellipticity {d : ℕ} [NeZero d]
    (Q : TriadicCube d) (a : TriadicCoeffFamily d) (s₀ : {r : ℝ // 0 < r})
    {s : ℝ} (hs : 0 < s) :
    (HomogenizationErrorOnCube Q s .infinity (.finite 2) a (scalarMatrix s₀)) ^ 2 ≤
      2 * relativeCoarseEllipticity Q a s s₀ := by
  obtain ⟨hB, hS⟩ := finiteCutoff_ellipticity_two_le_one Q a hs
  have h := Algsuperdiff.Section3.Provider.ErrorComparison.homogenizationErrorOnCube_infinity_two_sq_add_two_le_weightedEllipticity
    Q a hs s₀.2
  have hle := add_le_add (mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr s₀.2.le))
    (mul_le_mul_of_nonneg_left hS s₀.2.le)
  have hZ : 0 ≤ relativeCoarseEllipticity Q a s s₀ :=
    add_nonneg (mul_nonneg (inv_nonneg.mpr s₀.2.le)
      (LambdaSq_finite_nonneg Q a hs (by norm_num)))
      (mul_nonneg s₀.2.le (inv_nonneg.mpr (lambdaSq_finite_nonneg Q a hs (by norm_num))))
  change _ ≤ relativeCoarseEllipticity Q a s s₀ at hle
  linarith only [h.trans hle, hZ]

/-- At fixed order one, increasing the scale exponent decreases relative ellipticity. -/
theorem finiteCutoff_ellipticity_antitone {d : ℕ} [NeZero d]
    (Q : TriadicCube d) (a : TriadicCoeffFamily d) (s₀ : {r : ℝ // 0 < r})
    {t s : ℝ} (ht : 0 < t) (hts : t < s) :
    relativeCoarseEllipticity Q a s s₀ ≤ relativeCoarseEllipticity Q a t s₀ := by
  have hB := LambdaSq_finite_antitone Q a ht hts (show (1 : ℝ) ≤ 1 by norm_num)
  have hS := lambdaSq_finite_mono Q a ht hts (show (1 : ℝ) ≤ 1 by norm_num)
  have htpos := lambdaSq_finite_pos Q a ht (show (1 : ℝ) ≤ 1 by norm_num)
  exact add_le_add (mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr s₀.2.le))
    (mul_le_mul_of_nonneg_left (inv_anti₀ htpos hS) s₀.2.le)

end SpontaneousStochasticity.Defect
