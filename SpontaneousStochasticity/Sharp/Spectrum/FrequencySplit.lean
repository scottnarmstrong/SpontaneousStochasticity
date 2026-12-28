module

public import SpontaneousStochasticity.Sharp.Spectrum.SpectralMoments
import SpontaneousStochasticity.Riesz.CyclicMultiplier

/-! # A bounded split of the potential projection -/

public section

namespace SpontaneousStochasticity.Sharp.Spectrum

open MeasureTheory Homogenization TranslationSpectral Riesz EuclideanProjection
open scoped ENNReal

noncomputable section

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

-- The sharp low-frequency ball is convenient since the inverse symbol only
-- occurs off that ball.
@[expose] def lowSymbol (r : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  if ‖ξ‖ ≤ r then 1 else 0

@[expose] def inverseSymbol (r : ℝ) (a : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  if ‖ξ‖ ≤ r then 0 else
    -Complex.I * (ξ a : ℂ) / (‖ξ‖ : ℂ)^2

theorem measurable_lowSymbol (r : ℝ) : Measurable (lowSymbol (d := d) r) :=
  Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
    measurable_const measurable_const

theorem measurable_inverseSymbol (r : ℝ) (a : Fin d) : Measurable (inverseSymbol r a) := by
  apply Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
    measurable_const
  have ha : Measurable (fun ξ : EuclideanSpace ℝ (Fin d) => (ξ a : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (PiLp.continuous_apply 2 _ a).measurable
  exact (measurable_const.mul ha).div
    ((Complex.continuous_ofReal.measurable.comp continuous_norm.measurable).pow_const 2)

theorem norm_lowSymbol_le (r : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖lowSymbol r ξ‖ ≤ 1 := by
  unfold lowSymbol
  split <;> simp

/-- Away from the frequency ball the inverse gradient symbol is bounded by the
reciprocal radius of the ball. -/
theorem norm_inverseSymbol_le {r : ℝ} (hr : 0 < r) (a : Fin d)
    (ξ : EuclideanSpace ℝ (Fin d)) : ‖inverseSymbol r a ξ‖ ≤ r⁻¹ := by
  unfold inverseSymbol
  split
  · simp [hr.le]
  · rename_i h
    have hξ : 0 < ‖ξ‖ := hr.trans (lt_of_not_ge h)
    rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_pow,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hξ.le]
    apply (div_le_iff₀ (sq_pos_of_pos hξ)).mpr
    calc
      _ ≤ ‖ξ‖ := PiLp.norm_apply_le ξ a
      _ ≤ r⁻¹ * ‖ξ‖^2 := by
        rw [← div_eq_inv_mul]
        apply (le_div_iff₀ hr).mpr
        nlinarith [mul_le_mul_of_nonneg_right (lt_of_not_ge h).le hξ.le]

private theorem gradient_split_symbol (r : ℝ) (a b : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) :
    (euclideanGradientSymbol ξ a b : ℂ) =
      lowSymbol r ξ * (euclideanGradientSymbol ξ a b : ℂ) +
        inverseSymbol r a ξ * ((ξ b : ℂ) * Complex.I) := by
  unfold lowSymbol inverseSymbol
  split <;> simp only [one_mul, zero_mul, add_zero, zero_add]
  simp only [euclideanGradientSymbol, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_pow]
  calc
    _ = ((ξ a : ℂ) * (ξ b : ℂ)) / (‖ξ‖ : ℂ)^2 := rfl
    _ = _ := by
      rw [div_mul_eq_mul_div]
      congr 1
      linear_combination ((ξ a : ℂ) * (ξ b : ℂ)) * Complex.I_sq

/-- The bounded part of the spectral calculus, with the shell measure fixed. -/
@[expose] def boundedShellMultiplier (hP : ShellLaw d γ cstar P)
    (m : EuclideanSpace ℝ (Fin d) → ℂ) (hm : Measurable m)
    {M : ℝ} (hM : ∀ ξ, ‖m ξ‖ ≤ M) : Lp ℂ 2 P.toMeasure →L[ℂ] Lp ℂ 2 P.toMeasure :=
  unitaryBoundedMultiplier (shellEuclideanTranslation hP)
    (shellEuclideanTranslation_zero hP) (shellEuclideanTranslation_add hP)
    (continuous_shellEuclideanTranslation hP) m hm hM

theorem boundedShellMultiplier_apply (hP : ShellLaw d γ cstar P)
    (f : Lp ℂ 2 P.toMeasure) (m : EuclideanSpace ℝ (Fin d) → ℂ) (hm : Measurable m)
    {M : ℝ} (hM : ∀ ξ, ‖m ξ‖ ≤ M)
    (hmem : MemLp m 2 (shellSpectralMeasure hP f : Measure (EuclideanSpace ℝ (Fin d)))) :
    boundedShellMultiplier hP m hm hM f = shellSpectralApply hP f m hmem :=
  unitaryBoundedMultiplier_apply _ _ _ _ m hm hM f hmem

theorem norm_boundedShellMultiplier_apply_le (hP : ShellLaw d γ cstar P)
    (f : Lp ℂ 2 P.toMeasure) (m : EuclideanSpace ℝ (Fin d) → ℂ) (hm : Measurable m)
    {M : ℝ} (hM : ∀ ξ, ‖m ξ‖ ≤ M) :
    ‖boundedShellMultiplier hP m hm hM f‖ ≤ M * ‖f‖ := by
  exact ((boundedShellMultiplier hP m hm hM).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (norm_unitaryBoundedMultiplier_le _ _ _ _ _ _ _) (norm_nonneg _))

/-- The low-frequency projection entry, as a scalar multiplier. -/
@[expose] def lowGradient (r : ℝ) (a b : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  lowSymbol r ξ * (euclideanGradientSymbol ξ a b : ℂ)

theorem measurable_lowGradient (r : ℝ) (a b : Fin d) : Measurable (lowGradient r a b) :=
  (measurable_lowSymbol r).mul (measurable_complexGradientSymbol_entry a b)

theorem norm_lowGradient_le (r : ℝ) (a b : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖lowGradient r a b ξ‖ ≤ 1 := by
  rw [lowGradient, norm_mul]
  exact (mul_le_mul (norm_lowSymbol_le r ξ) (norm_complexGradientSymbol_entry_le a b ξ)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- The potential projection entry splits into a low-frequency entry and a
bounded inverse applied to the coordinate derivative. -/
theorem projection_entry_split (hP : ShellLaw d γ cstar P) (hd : 1 ≤ d)
    {r : ℝ} (hr : 0 < r) (a b i : Fin d) :
    let F := rieszComplexCoordinate b (shellForcingL2 hP 0 (basisVec i) (basis_vecNorm_eq_one i))
    boundedShellMultiplier hP (fun ξ => (euclideanGradientSymbol ξ a b : ℂ))
        (measurable_complexGradientSymbol_entry a b) (norm_complexGradientSymbol_entry_le a b) F =
      boundedShellMultiplier hP (lowGradient r a b) (measurable_lowGradient r a b)
        (norm_lowGradient_le r a b) F +
      boundedShellMultiplier hP (inverseSymbol r a) (measurable_inverseSymbol r a)
        (norm_inverseSymbol_le hr a) (derivativeEntryL2 hP hd b b i) := by
  intro F
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := shellSpectralMeasure hP F
  let m := fun ξ : EuclideanSpace ℝ (Fin d) => (euclideanGradientSymbol ξ a b : ℂ)
  let mL := lowGradient r a b
  let q := inverseSymbol r a
  let n := fun ξ : EuclideanSpace ℝ (Fin d) => (ξ b : ℂ) * Complex.I
  obtain ⟨hn, he⟩ := column_generator hP hd b b i
  have hm : MemLp m 2 μ := MemLp.of_bound
    (measurable_complexGradientSymbol_entry a b).aestronglyMeasurable 1
    (ae_of_all _ (norm_complexGradientSymbol_entry_le a b))
  have hL : MemLp mL 2 μ := MemLp.of_bound (measurable_lowGradient r a b).aestronglyMeasurable 1
    (ae_of_all _ (norm_lowGradient_le r a b))
  have hq : MemLp q ∞ μ := MemLp.of_bound (measurable_inverseSymbol r a).aestronglyMeasurable _
    (ae_of_all _ (norm_inverseSymbol_le hr a))
  have hn' : MemLp n 2 μ := hn
  have hqn : MemLp (fun ξ => q ξ * n ξ) 2 μ :=
    (ContinuousLinearMap.mul ℂ ℂ).memLp_of_bilin 2 hq hn'
  rw [boundedShellMultiplier_apply _ _ _ _ _ hm,
    boundedShellMultiplier_apply _ _ _ _ _ hL, he]
  have hprod :
      boundedShellMultiplier hP q (measurable_inverseSymbol r a) (norm_inverseSymbol_le hr a)
        (shellSpectralApply hP F n hn') =
        shellSpectralApply hP F (fun ξ => q ξ * n ξ) hqn :=
    unitaryBoundedMultiplier_spectralApply _ _ _ _ F q n
      (measurable_inverseSymbol r a) (norm_inverseSymbol_le hr a) hn' hqn
  rw [hprod]
  simp only [shellSpectralApply, unitarySpectralApply, ← map_add]
  congr 1
  apply Lp.ext
  filter_upwards [hm.coeFn_toLp, hL.coeFn_toLp, hqn.coeFn_toLp,
    Lp.coeFn_add (hL.toLp _) (hqn.toLp _)] with ξ h₁ h₂ h₃ h₄
  change hm.toLp m ξ = (hL.toLp mL + hqn.toLp _) ξ
  rw [h₁, h₄, Pi.add_apply, h₂, h₃]
  exact gradient_split_symbol r a b ξ

/-- The squared norm of a low-frequency entry is at most the spectral mass
of its input in the frequency ball. -/
theorem norm_sq_lowGradient_le (hP : ShellLaw d γ cstar P)
    (r : ℝ) (a b : Fin d) (F : Lp ℂ 2 P.toMeasure) :
    ‖boundedShellMultiplier hP (lowGradient r a b) (measurable_lowGradient r a b)
      (norm_lowGradient_le r a b) F‖ ^ 2 ≤
        (shellSpectralMeasure hP F : Measure (EuclideanSpace ℝ (Fin d))).real {ξ | ‖ξ‖ ≤ r} := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := shellSpectralMeasure hP F
  have hm : MemLp (lowGradient r a b) 2 μ := MemLp.of_bound
    (measurable_lowGradient r a b).aestronglyMeasurable 1
    (ae_of_all _ (norm_lowGradient_le r a b))
  rw [boundedShellMultiplier_apply _ _ _ _ _ hm]
  change ‖unitarySpectralApply (shellEuclideanTranslation hP)
    (shellEuclideanTranslation_zero hP) (shellEuclideanTranslation_add hP)
    (continuous_shellEuclideanTranslation hP) F _ hm‖^2 ≤ _
  have hh := norm_sq_unitarySpectralApply (shellEuclideanTranslation hP)
    (shellEuclideanTranslation_zero hP) (shellEuclideanTranslation_add hP)
    (continuous_shellEuclideanTranslation hP) F (lowGradient r a b) hm
  change ‖unitarySpectralApply (shellEuclideanTranslation hP)
    (shellEuclideanTranslation_zero hP) (shellEuclideanTranslation_add hP)
    (continuous_shellEuclideanTranslation hP) F _ hm‖^2 = ∫ ξ, ‖lowGradient r a b ξ‖^2 ∂μ at hh
  refine hh.trans_le ?_
  let S : Set (EuclideanSpace ℝ (Fin d)) := {ξ | ‖ξ‖ ≤ r}
  have hS : MeasurableSet S := measurableSet_le continuous_norm.measurable measurable_const
  change (∫ ξ, ‖lowGradient r a b ξ‖^2 ∂μ) ≤ μ.real S
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  calc
    _ ≤ ∫ ξ, S.indicator (fun _ => (1 : ℝ)) ξ ∂μ := by
      apply integral_mono hi ((integrable_const _).indicator hS)
      intro ξ
      by_cases h : ξ ∈ S
      · rw [Set.indicator_of_mem h]
        simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (norm_lowGradient_le r a b ξ) 2
      · rw [Set.indicator_of_notMem h]
        have hn : ¬ ‖ξ‖ ≤ r := h
        simp [lowGradient, lowSymbol, hn]
    _ = _ := by rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]

private theorem norm_sq_sum_le {E : Type*} [NormedAddCommGroup E] (v : Fin d → E) :
    ‖∑ j, v j‖^2 ≤ (d : ℝ) * ∑ j, ‖v j‖^2 := by
  calc
    _ ≤ (∑ j, ‖v j‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ _ := by
      simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d => (1 : ℝ)) (fun j => ‖v j‖)

/-- The non-degeneracy constant is bounded by the small-frequency masses of
the original column and the drift energy times the inverse radius squared. -/
theorem projected_energy_le (hP : ShellLaw d γ cstar P) (hd : 1 ≤ d)
    {r : ℝ} (hr : 0 < r) (i : Fin d) :
    let F := fun b => rieszComplexCoordinate b
      (shellForcingL2 hP 0 (basisVec i) (basis_vecNorm_eq_one i))
    cstar * Real.log 3 ≤
      2 * (d : ℝ)^2 * (∑ b : Fin d, (shellSpectralMeasure hP (F b) :
        Measure (EuclideanSpace ℝ (Fin d))).real {ξ | ‖ξ‖ ≤ r}) +
      2 * (d : ℝ) * r⁻¹^2 * ‖driftL2 hP hd i‖^2 := by
  intro F
  let L (a b : Fin d) := boundedShellMultiplier hP (lowGradient r a b)
    (measurable_lowGradient r a b) (norm_lowGradient_le r a b) (F b)
  let Q (a : Fin d) := boundedShellMultiplier hP (inverseSymbol r a)
    (measurable_inverseSymbol r a) (norm_inverseSymbol_le hr a)
  have he (a : Fin d) : shellGradientMultiplier hP F a =
      (∑ b, L a b) + Q a (driftL2 hP hd i) := by
    simp only [shellGradientMultiplier, LinearMap.pi_apply, LinearMap.sum_apply,
      LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearMap.proj_apply]
    have h (b : Fin d) := projection_entry_split hP hd hr a b i
    change (∑ b : Fin d, boundedShellMultiplier hP
      (fun ξ => (euclideanGradientSymbol ξ a b : ℂ))
      (measurable_complexGradientSymbol_entry a b) (norm_complexGradientSymbol_entry_le a b)
      (F b)) = _
    calc
      _ = ∑ b : Fin d, (L a b + Q a (derivativeEntryL2 hP hd b b i)) :=
        Finset.sum_congr rfl fun b _ => h b
      _ = _ := by rw [Finset.sum_add_distrib, driftL2, map_sum]
  have hL (a : Fin d) : ‖∑ b, L a b‖^2 ≤ (d : ℝ) *
      ∑ b : Fin d, (shellSpectralMeasure hP (F b) :
        Measure (EuclideanSpace ℝ (Fin d))).real {ξ | ‖ξ‖ ≤ r} :=
    (norm_sq_sum_le _).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun b _ => norm_sq_lowGradient_le hP r a b (F b)) (Nat.cast_nonneg _))
  have hQ (a : Fin d) : ‖Q a (driftL2 hP hd i)‖^2 ≤
      r⁻¹^2 * ‖driftL2 hP hd i‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_boundedShellMultiplier_apply_le hP _ _ _ _) _
  rw [← projected_column_energy hP i]
  change (∑ a : Fin d, ‖shellGradientMultiplier hP F a‖^2) ≤ _
  simp_rw [he]
  calc
    _ ≤ ∑ a : Fin d, (2 * ‖∑ b, L a b‖^2 + 2 * ‖Q a (driftL2 hP hd i)‖^2) := by
      apply Finset.sum_le_sum
      intro a _
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
      nlinarith [sq_nonneg (‖∑ b, L a b‖ - ‖Q a (driftL2 hP hd i)‖)]
    _ ≤ ∑ _ : Fin d, (2 * ((d : ℝ) * ∑ b : Fin d, (shellSpectralMeasure hP (F b) :
          Measure (EuclideanSpace ℝ (Fin d))).real {ξ | ‖ξ‖ ≤ r}) +
          2 * (r⁻¹^2 * ‖driftL2 hP hd i‖^2)) :=
      Finset.sum_le_sum fun a _ => add_le_add (by linarith [hL a]) (by linarith [hQ a])
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end
end SpontaneousStochasticity.Sharp.Spectrum
