module

public import SpontaneousStochasticity.Deductions.Signal.Kernel

/-! # The real part of the linear-response integrand in Proposition 2.12 -/

public section

namespace SpontaneousStochasticity.Deductions.Signal

open Homogenization MeasureTheory Sharp Sharp.Spectrum PathResults PathResults.FreeResponse

noncomputable section

variable {d : ℕ} {R t : ℝ}

/-- The stationary velocity averaged against the signed spatial kernel. -/
@[expose] def averageDrift (i : Fin d) (R t : ℝ) (j : ShellSequence d) : ℝ :=
  ∫ y, kappa i R t y * Sharp.drift j y i

private def cosineResponse (i : Fin d) (n R t : ℝ) (j : ShellSequence d)
    (p : Cylinder d) : ℝ :=
  base R t p * wave i n R t p.1 (p.2.1-p.2.2) * Sharp.drift j p.2.1 i

private theorem cosineResponse_eq (i : Fin d) (n R t : ℝ) (j : ShellSequence d)
    (p : Cylinder d) :
    cosineResponse i n R t j p = Real.exp (n^2) * (kernel i n R t j p).re := by
  have he : Real.exp (n^2) * Real.exp (-(n^2) * (1-p.1/t)) =
      Real.exp (n^2 * (p.1/t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hf : (Complex.exp (Complex.I * ↑(n*(p.2.1 i-p.2.2 i)/R))).re =
      Real.cos (n*(p.2.1 i-p.2.2 i)/R) := by
    rw [mul_comm, Complex.exp_ofReal_mul_I_re]
  simp only [cosineResponse, wave, Pi.sub_apply, kernel, variationKernel, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, hf]
  rw [← he]
  unfold base PathResults.FreeResponse.weight
  ring

private theorem firstVariation_im (i : Fin d) (n : ℝ) (j : ShellSequence d)
    (h : variationIntegrable i n R t j) :
    Integrable (cosineResponse i n R t j) (cyl d t) ∧
      Real.exp (n^2) * (firstVariation i n R t j).im =
        (2*n/R) * ∫ p, cosineResponse i n R t j p ∂cyl d t := by
  have hi : Integrable (kernel i n R t j) (cyl d t) := h.1
  have he : (∫ p, kernel i n R t j p ∂cyl d t) =
      ∫ s in Set.Ioc 0 t, ∫ y, ∫ x, variationKernel i n R t j s y x := by
    rw [integral_prod _ hi]
    apply integral_congr_ae
    filter_upwards [hi.prod_right_ae] with s hs
    exact integral_prod _ hs
  have hp : (2 * Complex.I * (n : ℂ) / (R : ℂ)) = (↑(2*n/R) : ℂ) * Complex.I := by
    push_cast
    ring
  refine ⟨(hi.re.const_mul (Real.exp (n^2))).congr (ae_of_all _ fun p =>
    (cosineResponse_eq i n R t j p).symm), ?_⟩
  simp_rw [cosineResponse_eq]
  rw [firstVariation, ← he, hp, integral_const_mul]
  have hre : (∫ p, (kernel i n R t j p).re ∂cyl d t) =
      (∫ p, kernel i n R t j p ∂cyl d t).re := integral_re (𝕜 := ℂ) hi
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul, zero_add, sub_zero, add_zero, hre]
  ring

/-- The factor left in the detector is four times the terminal damping, divided by the radius. -/
theorem signal_prefactor (i : Fin d) (hR : 0 < R) (j : ShellSequence d) :
    (4 * Real.exp (-6) / R) * Deductions.signal i R t j =
      Real.exp (-2) * (firstVariation i 2 R t j).im -
        2 * Real.exp (-5) * (firstVariation i 1 R t j).im := by
  unfold Deductions.signal
  have he : Real.exp (-6) * Real.exp 6 = 1 := by rw [← Real.exp_add]; norm_num
  have hf : (4 * Real.exp (-6) / R) * (Real.exp 6 * R / 4) = 1 := by
    calc
      _ = Real.exp (-6) * Real.exp 6 := by field_simp [hR.ne']
      _ = 1 := he
  rw [← mul_assoc, hf, one_mul]

/-- Expanding both responses gives the signed kernel paired with the shell velocity. -/
theorem signal_eq_averageDrift {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (hd : 1 ≤ d) (i : Fin d)
    (hR : 0 < R) (ht : 0 < t) :
    Deductions.signal i R t =ᵐ[P.toMeasure] averageDrift i R t := by
  filter_upwards [(mean_cost hP hd i hR ht).1] with j hj
  obtain ⟨h₁, he₁⟩ := firstVariation_im i 1 j (integrable_variation 1 hR ht hj)
  obtain ⟨h₂, he₂⟩ := firstVariation_im i 2 j (integrable_variation 2 hR ht hj)
  have he (p : Cylinder d) :
      signedDensity i R t p * Sharp.drift j p.2.1 i =
        cosineResponse i 2 R t j p - cosineResponse i 1 R t j p := by
    unfold signedDensity cosineResponse
    ring
  have hF : Integrable (fun p : Cylinder d => signedDensity i R t p * Sharp.drift j p.2.1 i)
      (cyl d t) := (h₂.sub h₁).congr (ae_of_all _ fun p => (he p).symm)
  have ha : averageDrift i R t j = ∫ p, signedDensity i R t p * Sharp.drift j p.2.1 i ∂cyl d t := by
    rw [marginal_eq hF, averageDrift]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by simp only [kappa, integral_mul_const]
  have hExp₂ : Real.exp 6 * Real.exp (-2) = Real.exp ((2 : ℝ)^2) := by
    rw [← Real.exp_add]; norm_num
  have hExp₁ : Real.exp 6 * Real.exp (-5) = Real.exp ((1 : ℝ)^2) := by
    rw [← Real.exp_add]; norm_num
  rw [ha]
  simp_rw [he]
  rw [integral_sub h₂ h₁, Deductions.signal]
  calc
    _ = R/4 * ((Real.exp 6 * Real.exp (-2)) * (firstVariation i 2 R t j).im -
        2 * ((Real.exp 6 * Real.exp (-5)) * (firstVariation i 1 R t j).im)) := by ring
    _ = _ := by
      rw [hExp₂, hExp₁, he₂, he₁]
      field_simp [hR.ne']
      ring

end

end SpontaneousStochasticity.Deductions.Signal
