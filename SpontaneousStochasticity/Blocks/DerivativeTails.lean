module

public import SpontaneousStochasticity.Blocks.Fields
public import Homogenization.Probability.IndependentSums.WeakOrlicz
import SpontaneousStochasticity.Blocks.DerivativeGauge
import SpontaneousStochasticity.Blocks.Fields
import Homogenization.Probability.IndependentSums.WeakOrlicz
import Algsuperdiff.Section3.Provider.Stream.LargeCubeLinfty
import Homogenization.Probability.IndependentSums.GammaSigma.Basic
import SpontaneousStochasticity.Blocks.ShellScale
import SpontaneousStochasticity.CoarseObservables.Model
import Algsuperdiff.Section3.Provider.Stream.TranslatedTransport
import Algsuperdiff.Section3.Provider.Orlicz.TsumTriangle

/-! # Gaussian estimates for scaled block derivatives

Sum the single-shell gauges with their geometric weights. The estimate
also covers the observation cube enlarged by three scales.
-/

public section

namespace SpontaneousStochasticity.Blocks

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section3.Provider.Stream
open Homogenization Homogenization.IndependentSums MeasureTheory

private theorem largeCubeDerivGauge_rescale {d : ℕ} (ell n k : ℤ)
    (hk : n < k) (hell : ell ≤ n + 3) (j : ShellField d) :
    largeCubeDerivGauge ell ell j ≤ (9 * (3 : ℝ) ^ (ell - k)) * largeCubeDerivGauge ell k j := by
  let r : ℝ := (3 : ℝ) ^ (ell - k)
  have hr : 0 < r := by dsimp [r]; positivity
  have hr9 : r ≤ 9 := by
    have h := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
      (show ell - k ≤ 2 by omega)
    norm_num at h
    exact h
  have hL : (3 : ℝ) ^ ell = r * (3 : ℝ) ^ k := by
    rw [show ell = ell - k + k by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
  have hL2 : (3 : ℝ) ^ (2 * ell) = r ^ 2 * (3 : ℝ) ^ (2 * k) := by
    simp only [two_mul, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), hL]
    ring
  let U := (3 : ℝ) ^ k * localCubeDerivNorm ell j
  let V := (3 : ℝ) ^ (2 * k) * localCubeSecondDerivNorm ell j
  have hU : 0 ≤ U := mul_nonneg (by positivity) (localCubeDerivNorm_nonneg ell j)
  have hV : 0 ≤ V := mul_nonneg (by positivity) (localCubeSecondDerivNorm_nonneg ell j)
  calc
    _ = r * U + r ^ 2 * V := by
      unfold largeCubeDerivGauge
      rw [hL2, show (3 : ℝ) ^ ell = r * (3 : ℝ) ^ k from hL]
      simp only [U, V, mul_assoc]
    _ ≤ (9 * r) * U + (9 * r) * V :=
      add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hr]) hU)
        (mul_le_mul_of_nonneg_right (by
          rw [pow_two, mul_comm 9]
          exact mul_le_mul_of_nonneg_left hr9 hr.le) hV)
    _ = _ := (mul_add _ _ _).symm

private theorem derivative_scale_eq (gamma : ℝ) (ell k : ℤ) :
    (3 : ℝ) ^ (ell - k) * (3 : ℝ) ^ (gamma * (k : ℝ)) =
      (3 : ℝ) ^ ell * (3 : ℝ) ^ ((gamma - 1) * (k : ℝ)) := by
  rw [← Real.rpow_intCast, ← Real.rpow_intCast (3 : ℝ) ell,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  congr 1
  push_cast
  ring

private noncomputable def derivativeShellFactor (d : ℕ) : ℝ :=
  9 * shellW1InfConst d * Real.sqrt 3

private theorem derivativeShellFactor_pos (d : ℕ) : 0 < derivativeShellFactor d :=
  mul_pos (mul_pos (by norm_num) (shellW1InfConst_pos d)) (Real.sqrt_pos.2 (by norm_num))

private theorem derivativeShell_tail {d : ℕ} (M : ABKModel d) (ell n k : ℤ)
    (hk : n < k) (hell : ell ≤ n + 3) (z : Vec d) :
    IsBigOWith M.P.toMeasure (gammaSigma 2)
      (fun j => largeCubeDerivGauge ell ell (ShellField.translate z (j k)))
      (derivativeShellFactor d * (3 : ℝ) ^ ell * (3 : ℝ) ^ ((M.gamma - 1) * (k : ℝ))) := by
  have htail := isBigOWith_gammaSigma_shellObservable_translate M k z
    (measurable_largeCubeDerivGauge ell k)
    (isBigOWith_gammaSigma_largeCubeDerivGauge M (l := ell) hk)
  have hle : Real.sqrt (max 1 ((ell : ℝ) - (n : ℝ))) ≤ Real.sqrt 3 := by
    apply Real.sqrt_le_sqrt (max_le (by norm_num) _)
    have h : (ell : ℝ) ≤ n + 3 := by exact_mod_cast hell
    linarith only [h]
  refine (((htail.const_mul (show 0 ≤ 9 * (3 : ℝ) ^ (ell - k) by positivity)).of_le
    fun j => largeCubeDerivGauge_rescale ell n k hk hell (ShellField.translate z (j k)))).mono_scale ?_
  calc
    _ ≤ (9 * (3 : ℝ) ^ (ell - k)) *
        (shellW1InfConst d * Real.sqrt 3 * (3 : ℝ) ^ (M.gamma * (k : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hle (shellW1InfConst_pos d).le) (by positivity)) (by positivity)
    _ = _ := by
      unfold derivativeShellFactor
      rw [show (9 * (3 : ℝ) ^ (ell - k)) *
        (shellW1InfConst d * Real.sqrt 3 * (3 : ℝ) ^ (M.gamma * (k : ℝ))) =
          (9 * shellW1InfConst d * Real.sqrt 3) *
            ((3 : ℝ) ^ (ell - k) * (3 : ℝ) ^ (M.gamma * (k : ℝ))) by ring,
        derivative_scale_eq]
      ring

private theorem derivativeBlock_raw_tail {d : ℕ} (M : ABKModel d) (ell n b : ℤ)
    (hnb : n < b) (hell : ell ≤ n + 3) (z : Vec d) :
    IsBigOWith M.P.toMeasure (gammaSigma 2)
      (fun j => ∑ k ∈ Finset.Ioc n b, largeCubeDerivGauge ell ell (ShellField.translate z (j k)))
      (gammaTriangleConst 2 * derivativeShellFactor d * (3 : ℝ) ^ ell *
        (3 : ℝ) ^ ((M.gamma - 1) * (n : ℝ))) := by
  let G (k : ℤ) (j : ShellSequence d) := largeCubeDerivGauge ell ell (ShellField.translate z (j k))
  let A (k : ℤ) := derivativeShellFactor d * (3 : ℝ) ^ ell *
    (3 : ℝ) ^ ((M.gamma - 1) * (k : ℝ))
  have hs : (Finset.Ioc n b).Nonempty := ⟨b, Finset.mem_Ioc.mpr ⟨hnb, le_rfl⟩⟩
  have hG (k : ℤ) (j : ShellSequence d) : 0 ≤ G k j := largeCubeDerivGauge_nonneg _ _ _
  have hsum := isBigO_finset_sum_of_isBigO_gammaSigma (μ := M.P.toMeasure) (Finset.Ioc n b)
    (X := G) (a := A) (σ := 2) (by norm_num) hs
    (fun k _ => mul_pos (mul_pos (derivativeShellFactor_pos d) (by positivity)) (by positivity))
    (fun k hk => (Provider.Orlicz.isBigOWith_iff_isBigO_of_nonneg (hG k)).1
      (derivativeShell_tail M ell n k (Finset.mem_Ioc.mp hk).1 hell z))
    (fun k _ => ((measurable_largeCubeDerivGauge ell ell).comp
      (ShellField.measurable_translate z)).comp (measurable_pi_apply k))
  refine ((Provider.Orlicz.isBigOWith_iff_isBigO_of_nonneg
    (fun j => Finset.sum_nonneg fun k _ => hG k j)).2 hsum).mono_scale ?_
  simp only [A, ← Finset.mul_sum]
  rw [mul_assoc (gammaTriangleConst 2), mul_assoc (gammaTriangleConst 2)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sum_Ioc_rpow_gamma_sub_one_le M.shellPrefix.gamma_le_quarter hnb.le)
      (mul_nonneg (derivativeShellFactor_pos d).le (by positivity))) gammaTriangleConst_pos.le

private theorem normalized_derivative_amplitude_le {gamma cstar sigma D : ℝ} (hg : 0 < gamma)
    (hc : 0 < cstar) (hD : 0 ≤ D) {m a : ℤ} (ha : (a : ℝ) ≤ gamma⁻¹)
    (ell : ℤ)
    (hscale : sigma⁻¹ * (3 : ℝ) ^ (gamma * ((m + a : ℤ) : ℝ)) ≤
      2 * Real.sqrt (gamma / cstar) * (3 : ℝ) ^ (gamma * (a : ℝ))) :
    sigma⁻¹ * (D * (3 : ℝ) ^ ell * (3 : ℝ) ^ ((gamma - 1) * ((m + a : ℤ) : ℝ))) ≤
      (6 * D / Real.sqrt cstar) * Real.sqrt gamma * (3 : ℝ) ^ (ell - m - a) := by
  have he : gamma * (a : ℝ) ≤ 1 := by
    calc
      _ ≤ gamma * gamma⁻¹ := mul_le_mul_of_nonneg_left ha hg.le
      _ = 1 := mul_inv_cancel₀ hg.ne'
  have hpow : (3 : ℝ) ^ (gamma * (a : ℝ)) ≤ 3 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) he
  have hscale' := hscale.trans (mul_le_mul_of_nonneg_left hpow
    (by positivity : 0 ≤ 2 * Real.sqrt (gamma / cstar)))
  rw [mul_assoc D, ← derivative_scale_eq, show ell - (m + a) = ell - m - a by omega]
  calc
    _ = D * (sigma⁻¹ * (3 : ℝ) ^ (gamma * ((m + a : ℤ) : ℝ))) *
        (3 : ℝ) ^ (ell - m - a) := by ring
    _ ≤ D * (2 * Real.sqrt (gamma / cstar) * 3) * (3 : ℝ) ^ (ell - m - a) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale' hD) (by positivity)
    _ = _ := by
      rw [Real.sqrt_div hg.le]
      ring

private noncomputable def blockDerivativeFactor (d : ℕ) : ℝ :=
  gammaTriangleConst 2 * derivativeShellFactor d

private theorem blockDerivativeFactor_pos (d : ℕ) : 0 < blockDerivativeFactor d :=
  mul_pos gammaTriangleConst_pos (derivativeShellFactor_pos d)

private theorem normalized_derivative_tail_of_scale {d : ℕ} {gamma cstar sigma : ℝ}
    (hgamma : 0 < gamma) (hcstar : 0 < cstar) (hs : 0 < sigma)
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (m a b ell : ℤ) (hab : a < b) (ha : (a : ℝ) ≤ gamma⁻¹)
    (hell : ell ≤ m + a + 3) (z : Vec d)
    (hscale : sigma⁻¹ * (3 : ℝ) ^ (gamma * ((m + a : ℤ) : ℝ)) ≤
      2 * Real.sqrt (gamma / cstar) * (3 : ℝ) ^ (gamma * (a : ℝ))) :
    IsBigOWith P.toMeasure (gammaSigma 2)
      (fun j => blockDerivativeSize ell z (fun x =>
        sigma⁻¹ • Cutoff.finiteShellIncrement j (m + a) (m + b) x))
      ((6 * blockDerivativeFactor d / Real.sqrt cstar) * Real.sqrt gamma *
        (3 : ℝ) ^ (ell - m - a)) := by
  let G (j : ShellSequence d) := ∑ k ∈ Finset.Ioc (m + a) (m + b),
    largeCubeDerivGauge ell ell (ShellField.translate z (j k))
  let A := blockDerivativeFactor d * (3 : ℝ) ^ ell *
    (3 : ℝ) ^ ((gamma - 1) * ((m + a : ℤ) : ℝ))
  have hc : 0 ≤ sigma⁻¹ := inv_nonneg.mpr hs.le
  have hG : IsBigOWith P.toMeasure (gammaSigma 2) G A :=
    derivativeBlock_raw_tail (CoarseObservables.cutoffABKModel P hP nu)
      ell (m + a) (m + b) (by omega) hell z
  have hle : sigma⁻¹ * A ≤
      (6 * blockDerivativeFactor d / Real.sqrt cstar) * Real.sqrt gamma * (3 : ℝ) ^ (ell - m - a) :=
    normalized_derivative_amplitude_le (m := m) hgamma hcstar
      (blockDerivativeFactor_pos d).le ha ell hscale
  have hN := IsBigOWith.mono_scale (IsBigOWith.const_mul hc hG) hle
  exact hN.of_le fun j => blockDerivativeSize_le_sum ell z hc j (m + a) (m + b)

/-- A Gaussian bound for the scaled first and second derivative suprema of
the normalized finite block, including the enlargement used for its tails. -/
theorem normalized_upperBlock_derivative_tail (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ gamma0 C : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧ 0 < C ∧
      ∀ (gamma : ℝ), 0 < gamma → gamma ≤ gamma0 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
          (nu : {v : ℝ // 0 < v}) (m a b ell : ℤ),
          0 ≤ a → a < b → (b : ℝ) ≤ gamma⁻¹ → ell ≤ m + a + 3 →
          ∀ z : Vec d, IsBigOWith P.toMeasure (gammaSigma 2)
            (fun j => blockDerivativeSize ell z (normalizedUpperBlock P hP nu m b a j))
            (C * Real.sqrt gamma * (3 : ℝ) ^ (ell - m - a)) := by
  obtain ⟨g0, hg0, hg032, hscale⟩ := normalized_shell_scale d cstar hcstar
  refine ⟨g0, 6 * blockDerivativeFactor d / Real.sqrt cstar, hg0, hg032,
    div_pos (mul_pos (by norm_num) (blockDerivativeFactor_pos d)) (Real.sqrt_pos.2 hcstar), ?_⟩
  intro gamma hgamma hsmall P hP nu m a b ell _ hab hb hell z
  have ha : (a : ℝ) ≤ gamma⁻¹ := (Int.cast_le.mpr hab.le).trans hb
  apply normalized_derivative_tail_of_scale hgamma hcstar (effectiveDiffusivity P hP m nu).2
    P hP nu m a b ell hab ha hell z
  simpa only [add_sub_cancel_left] using hscale gamma hgamma hsmall P hP nu (m + a) m

private theorem real_upperTail_le_exp_of_gammaTwo {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    {L : ℝ} (hL : 0 < L) (hX : IsBigOWith μ (gammaSigma 2) X L) {η : ℝ} (hη : 0 < η) :
    μ.real {ω | η < X ω} ≤ Real.exp 1 * Real.exp (-(η ^ 2 / L ^ 2)) := by
  by_cases h : L ≤ η
  · have H := (isBigOWith_gammaSigma_iff.mp hX) (t := η / L) ((one_le_div hL).mpr h)
    rw [show L * (η / L) = η by field_simp [hL.ne']] at H
    rw [Real.rpow_two, div_pow] at H
    exact H.trans (le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp zero_le_one))
  · have hlt : η < L := lt_of_not_ge h
    have hq : η ^ 2 / L ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hL)).mpr
      (pow_le_pow_left₀ hη.le hlt.le 2)
    calc
      _ ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := probReal_univ
      _ ≤ _ := by
        rw [← Real.exp_add]
        apply Real.one_le_exp
        linarith only [hq]

end SpontaneousStochasticity.Blocks
