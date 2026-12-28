module

public import Mathlib.Analysis.Distribution.Sobolev
import SpontaneousStochasticity.Endpoint.ProductEnergy
import SpontaneousStochasticity.Fractional.NormComparison

/-! # The positive-order half of bounded Hölder multiplication -/

public section

namespace SpontaneousStochasticity.Endpoint

open MeasureTheory TemperedDistribution FourierTransform
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

local notation "L²" => Lp (α := E) ℂ 2 volume

omit [SecondCountableTopology E] in
private theorem lintegral_lp_enorm_sq (u : L²) :
    (∫⁻ x, ‖u x‖ₑ ^ (2 : ℕ) ∂volume) = ‖u‖ₑ ^ (2 : ℕ) := by
  rw [Fractional.lintegral_enorm_sq_eq_eLpNorm_sq _ _ (Lp.aestronglyMeasurable _), ← Lp.enorm_def]

omit [SecondCountableTopology E] in
private theorem fractionalEnergy_congr {f g : E → ℂ} (h : f =ᵐ[volume] g) (θ : ℝ) :
    Fractional.fractionalEnergy θ volume f = Fractional.fractionalEnergy θ volume g := by
  apply lintegral_congr_ae
  filter_upwards [h] with x hx
  apply lintegral_congr_ae
  filter_upwards [h] with y hy
  rw [hx, hy]

omit [SecondCountableTopology E] in
private theorem lp_norm_smul_sq_le (b : E → ℝ) (M : ℝ)
    (hb : ∀ x, ‖b x‖ ≤ M) (u w : L²)
    (hw : ∀ᵐ x ∂volume, w x = b x • u x) :
    ‖w‖ₑ ^ (2 : ℕ) ≤ ENNReal.ofReal M ^ (2 : ℕ) * ‖u‖ₑ ^ (2 : ℕ) := by
  rw [← lintegral_lp_enorm_sq u, ← lintegral_lp_enorm_sq w,
    ← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono_ae
  filter_upwards [hw] with x hx
  rw [hx, enorm_smul, mul_pow, ← ofReal_norm]
  exact mul_le_mul_left (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hb x)) 2) _

/-- Multiplication of an L² density by a bounded Hölder function is bounded
in positive Bessel order, with the constant fixed before the coefficient.
Use `M = ‖b‖∞ + [b]_{C^β}` for the bound in §10. -/
theorem exists_positive_bessel_multiplier {θ β : ℝ} (hθ : 0 < θ) (hβ : θ < β)
    (hβ' : β ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : E → ℝ) (M : ℝ), 0 ≤ M →
      (∀ x, ‖b x‖ ≤ M) → (∀ x y, ‖b y - b x‖ ≤ M * ‖y - x‖ ^ β) →
      ∀ (u v : L²),
        besselPotential E ℂ θ (Lp.toTemperedDistribution u) = Lp.toTemperedDistribution v →
        ∃ w z : L², (∀ᵐ x ∂volume, w x = b x • u x) ∧
          besselPotential E ℂ θ (Lp.toTemperedDistribution w) = Lp.toTemperedDistribution z ∧
          ‖z‖ ≤ C * M * ‖v‖ := by
  obtain ⟨K, _, hKt, hcompare⟩ :=
    Fractional.exists_gagliardo_bessel_comparison (E := E) hθ (hβ.trans_le hβ')
  obtain ⟨J, hJ, hJbound⟩ := exists_fractionalEnergy_smul_le (E := E) hθ hβ
  let T := K * ((3 : ℝ≥0∞) + 2 * J) * K
  have hT : T < ⊤ := by
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top hKt (ENNReal.add_lt_top.mpr ⟨by norm_num, ENNReal.mul_lt_top (by norm_num) hJ⟩)) hKt
  refine ⟨Real.sqrt T.toReal, Real.sqrt_nonneg _, fun b M hM hb hb' u v hB => ?_⟩
  have hβpos : 0 < β := hθ.trans hβ
  have hbc : Continuous b := by
    apply continuous_iff_continuousAt.mpr
    intro x
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hc : ContinuousAt (fun r : ℝ => M * r ^ β) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr hβpos.le))
    obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousAt_iff.mp hc ε hε
    refine ⟨δ, hδ, fun y hy => ?_⟩
    rw [dist_eq_norm]
    have hn := hsmall (show dist ‖y - x‖ 0 < δ by
      rwa [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _), ← dist_eq_norm])
    rw [Real.zero_rpow hβpos.ne', mul_zero, dist_zero_right,
      Real.norm_of_nonneg (by positivity)] at hn
    exact (hb' x y).trans_lt hn
  let g : E → ℂ := fun x => b x • u x
  have hgMeas : Measurable g := hbc.measurable.smul (Lp.stronglyMeasurable u).measurable
  have hg : MemLp g 2 volume := by
    refine ((Lp.memLp u).const_smul M).mono hgMeas.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    change ‖b x • u x‖ ≤ ‖M • u x‖
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  let w := hg.toLp g
  have hw : (w : E → ℂ) =ᵐ[volume] g := hg.coeFn_toLp
  have hEw := hJbound b M hM hb hb' u (Lp.stronglyMeasurable u).measurable
  change Fractional.fractionalEnergy θ volume g ≤ _ at hEw
  rw [← fractionalEnergy_congr hw θ, lintegral_lp_enorm_sq] at hEw
  have hwD : ‖w‖ₑ ^ (2 : ℕ) + Fractional.fractionalEnergy θ volume (w : E → ℂ) ≤
      ((3 : ℝ≥0∞) + 2 * J) * ENNReal.ofReal M ^ (2 : ℕ) *
        (‖u‖ₑ ^ (2 : ℕ) + Fractional.fractionalEnergy θ volume (u : E → ℂ)) := by
    refine (add_le_add (lp_norm_smul_sq_le b M hb u w hw) hEw).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_pow hM]
    norm_num only [ENNReal.ofReal_ofNat]
    let L := ‖u‖ₑ ^ (2 : ℕ)
    let H := Fractional.fractionalEnergy θ volume (u : E → ℂ)
    let m := ENNReal.ofReal M ^ (2 : ℕ)
    change m * L + 2 * m * (H + L * J) ≤ (3 + 2 * J) * m * (L + H)
    calc
      _ = (1 + 2 * J) * m * L + 2 * m * H := by ring
      _ ≤ (3 + 2 * J) * m * L + (3 + 2 * J) * m * H := by
        gcongr
        · norm_num
        · exact le_add_of_nonneg_right (by positivity) |>.trans' (by norm_num)
      _ = _ := by ring
  have hv := (Fractional.exists_besselPotential_eq_lp_norm_le_iff θ u (norm_nonneg v)).mp
    ⟨v, hB, le_rfl⟩
  have hbound := (hcompare w).2.trans (mul_le_mul_right hwD K)
  have hD := (hcompare u).1.trans (mul_le_mul_right hv K)
  have htotal := (show _ ≤ K * ((3 : ℝ≥0∞) + 2 * J) *
      ENNReal.ofReal M ^ (2 : ℕ) * _ by simpa only [mul_assoc] using hbound).trans
    (mul_le_mul_right hD (K * ((3 : ℝ≥0∞) + 2 * J) * ENNReal.ofReal M ^ (2 : ℕ)))
  have hconst : ENNReal.ofReal (Real.sqrt T.toReal * M * ‖v‖) ^ (2 : ℕ) =
      K * ((3 : ℝ≥0∞) + 2 * J) * ENNReal.ofReal M ^ (2 : ℕ) *
        (K * ENNReal.ofReal ‖v‖ ^ (2 : ℕ)) := by
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ Real.sqrt T.toReal * M), mul_pow,
      ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_pow,
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hT.ne]
    unfold T
    ring
  rw [← hconst] at htotal
  obtain ⟨z, hz, hzC⟩ := (Fractional.exists_besselPotential_eq_lp_norm_le_iff θ w
    (by positivity : 0 ≤ Real.sqrt T.toReal * M * ‖v‖)).mpr htotal
  exact ⟨w, z, hw, hz, hzC⟩

end SpontaneousStochasticity.Endpoint
